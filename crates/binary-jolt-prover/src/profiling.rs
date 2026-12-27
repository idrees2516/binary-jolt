//! Measure the union of active entries, including concurrent entries on Rayon workers.
//! Install once before the measured run. Drain the profile after all proof handles close.

mod perfetto;
#[expect(
    unsafe_code,
    reason = "process counters require the platform rusage APIs"
)]
mod process;
use perfetto::Timeline;
pub use process::{diff_opt, sample_proc, Metrics, ProcSnapshot, KIB};

use binary_jolt_arith::FamilyKind;
use serde::Serialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, HashMap},
    fmt::{Debug, Result as FmtResult, Write},
    mem,
    sync::{Arc, Mutex, PoisonError},
    time::{Duration, Instant},
};
use tracing::{
    dispatcher::{self, DefaultGuard},
    field::{Field, Visit},
    span::{Attributes, Id, Record},
    subscriber::{self, SetGlobalDefaultError},
    Dispatch, Subscriber,
};
use tracing_subscriber::{
    filter::{filter_fn, LevelFilter},
    layer::{Context, SubscriberExt},
    registry::LookupSpan,
    Layer, Registry,
};

#[derive(Clone, Default)]
pub struct SpanProfiler(Arc<Mutex<Recording>>);

#[derive(Default)]
struct Recording {
    // Registry IDs can be recycled. The creation index identifies one lifetime.
    open: HashMap<Id, usize>,
    stages: Vec<Interval>,
    timeline: Timeline,
    spans: Vec<Lifetime>,
}

#[derive(Default)]
struct Fields(BTreeMap<&'static str, Value>);

impl Visit for Fields {
    fn record_str(&mut self, field: &Field, value: &str) {
        let _ = self.0.insert(field.name(), value.into());
    }

    fn record_u64(&mut self, field: &Field, value: u64) {
        let _ = self.0.insert(field.name(), value.into());
    }

    fn record_i64(&mut self, field: &Field, value: i64) {
        let _ = self.0.insert(field.name(), value.into());
    }

    fn record_f64(&mut self, field: &Field, value: f64) {
        let _ = self.0.insert(field.name(), value.into());
    }

    fn record_bool(&mut self, field: &Field, value: bool) {
        let _ = self.0.insert(field.name(), value.into());
    }

    fn record_debug(&mut self, field: &Field, value: &dyn Debug) {
        let _ = self.0.insert(field.name(), format!("{value:?}").into());
    }
}

#[derive(Default)]
struct Lifetime {
    fields: Fields,
    name: &'static str,
    parent_id: Option<usize>,
    enters: u64,
    active: usize,
    children: usize,
    start: Option<Sample>,
    self_since: Option<Instant>,
    self_time: Duration,
    metrics: Option<Metrics>,
}

#[derive(Clone, Copy)]
struct Sample {
    at: Instant,
    process: ProcSnapshot,
}

impl Sample {
    fn at(at: Instant) -> Self {
        Self {
            at,
            process: sample_proc().unwrap_or_default(),
        }
    }

    fn since(self, start: Self) -> Metrics {
        Metrics::between(
            self.at.duration_since(start.at).as_secs_f64() * 1e3,
            start.process,
            self.process,
        )
    }
}

struct Interval {
    id: usize,
    start: Sample,
    end: Sample,
}

impl Lifetime {
    // Only the intersection of child activity with our own entries reduces self time.
    fn update_self(&mut self, now: Instant) {
        if let Some(start) = self.self_since.take() {
            self.self_time += now.duration_since(start);
        }
        if self.start.is_some() && self.children == 0 {
            self.self_since = Some(now);
        }
    }
}

impl Recording {
    fn transition(&mut self, id: usize, entering: bool, now: Sample) {
        self.timeline.sample(now);
        let span = &mut self.spans[id];
        let start = mem::replace(&mut span.start, entering.then_some(now));
        span.update_self(now.at);
        if let Some(start) = start {
            let interval = now.since(start);
            span.metrics = Some(span.metrics.map_or(interval, |m| m.then(interval)));
        }
        let stage = if let Some(parent_id) = span.parent_id {
            let parent = &mut self.spans[parent_id];
            if entering {
                parent.children += 1;
            } else {
                parent.children -= 1;
            }
            parent.update_self(now.at);
            parent.parent_id.is_none() && parent.name == "rv64i.prove"
        } else {
            true
        };
        if stage {
            if let Some(start) = start {
                self.stages.push(Interval {
                    id,
                    start,
                    end: now,
                });
            }
        }
    }
}

impl<S: Subscriber + for<'a> LookupSpan<'a>> Layer<S> for SpanProfiler {
    fn on_new_span(&self, attrs: &Attributes<'_>, id: &Id, ctx: Context<'_, S>) {
        let mut fields = Fields::default();
        attrs.record(&mut fields);
        let parent = ctx.span(id).and_then(|span| span.parent().map(|p| p.id()));
        let mut run = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let parent_id = parent.and_then(|p| run.open.get(&p).copied());
        let index = run.spans.len();
        let _ = run.open.insert(id.clone(), index);
        run.spans.push(Lifetime {
            name: attrs.metadata().name(),
            fields,
            parent_id,
            ..Lifetime::default()
        });
    }

    fn on_record(&self, id: &Id, values: &Record<'_>, _: Context<'_, S>) {
        let mut fields = Fields::default();
        values.record(&mut fields);
        let mut run = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(&index) = run.open.get(id) {
            run.spans[index].fields.0.extend(fields.0);
        }
    }

    fn on_enter(&self, id: &Id, _: Context<'_, S>) {
        let mut run = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(&index) = run.open.get(id) {
            let now = Instant::now();
            run.timeline.enter(index, now);
            let span = &mut run.spans[index];
            span.enters += 1;
            span.active += 1;
            if span.active == 1 {
                run.transition(index, true, Sample::at(now));
            }
        }
    }

    fn on_exit(&self, id: &Id, _: Context<'_, S>) {
        let mut run = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(&index) = run.open.get(id) {
            let now = Instant::now();
            run.timeline.exit(index, now);
            let span = &mut run.spans[index];
            span.active -= 1;
            if span.active == 0 {
                run.transition(index, false, Sample::at(now));
            }
        }
    }

    fn on_close(&self, id: Id, _: Context<'_, S>) {
        let mut run = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let _ = run.open.remove(&id);
    }
}

#[derive(Serialize)]
pub struct SpanRecord {
    pub id: usize,
    pub parent_id: Option<usize>,
    pub name: &'static str,
    pub fields: BTreeMap<&'static str, Value>,
    pub enters: u64,
    pub self_ms: f64,
    #[serde(flatten)]
    pub metrics: Metrics,
}

/// Disjoint wall time and process deltas. Overlap belongs to the first active stage.
#[derive(Serialize)]
pub struct Stage {
    pub id: usize,
    pub name: &'static str,
    #[serde(flatten)]
    pub metrics: Metrics,
}

#[derive(Serialize)]
pub struct Profile {
    pub spans: Vec<SpanRecord>,
    pub top_level_spans: Vec<Stage>,
    pub unaccounted_ms: f64,
    /// Wall time with at least two active stages, counted once even for triple overlap.
    pub overlap_ms: f64,
    #[serde(skip)]
    timeline: Timeline,
    pub prove_ms: f64,
}

impl SpanProfiler {
    /// Collect only the requested phases on this thread before installing the
    /// proof subscriber. Sampling every segment can dominate a sizing pass.
    pub fn scoped_prefix(&self, prefix: &'static str) -> DefaultGuard {
        let subscriber = Registry::default()
            .with(filter_fn(move |meta| meta.name().starts_with(prefix)))
            .with(self.clone());
        dispatcher::set_default(&Dispatch::new(subscriber))
    }

    /// Use a global subscriber in benchmark binaries so worker threads share the registry.
    pub fn install() -> Result<Self, SetGlobalDefaultError> {
        let profiler = Self::default();
        subscriber::set_global_default(
            Registry::default()
                .with(LevelFilter::INFO)
                .with(profiler.clone()),
        )?;
        Ok(profiler)
    }

    /// For a standalone proof, count the stages inside rv64i.prove. For a block,
    /// count outer stream and recursion stages. Unentered lifetime markers never
    /// contribute to coverage. Only top-level deltas are disjoint.
    pub fn finish(&self, elapsed: Duration) -> Profile {
        let mut run = mem::take(&mut *self.0.lock().unwrap_or_else(PoisonError::into_inner));
        let end = Sample::at(Instant::now());
        run.timeline.finish(end.at);
        for id in 0..run.spans.len() {
            if run.spans[id].start.is_some() {
                run.transition(id, false, end);
            }
        }
        let standalone = run
            .spans
            .iter()
            .any(|span| span.parent_id.is_none() && span.name == "rv64i.prove" && span.enters > 0);
        run.stages.sort_by_key(|interval| interval.start.at);
        let mut covered_until: Option<Sample> = None;
        let mut overlap_until: Option<Instant> = None;
        let mut overlap = Duration::ZERO;
        let mut indices = HashMap::<usize, usize>::new();
        let mut top_level_spans = Vec::<Stage>::new();
        for Interval { id, mut start, end } in run.stages {
            let span = &run.spans[id];
            if standalone && span.parent_id.is_none() && span.name != "rv64i.witness_drop" {
                continue;
            }
            if let Some(last) = covered_until {
                if last.at > start.at {
                    // The intersection with prior coverage can itself be partly counted.
                    let from = overlap_until.unwrap_or(start.at).max(start.at);
                    let to = last.at.min(end.at);
                    if to > from {
                        overlap += to - from;
                        overlap_until = Some(to);
                    }
                    if last.at >= end.at {
                        continue;
                    }
                    start = last;
                }
            }
            covered_until = Some(end);
            let metrics = end.since(start);
            let index = *indices.entry(id).or_insert(top_level_spans.len());
            if let Some(stage) = top_level_spans.get_mut(index) {
                stage.metrics = stage.metrics.then(metrics);
            } else {
                top_level_spans.push(Stage {
                    id,
                    name: span.name,
                    metrics,
                });
            }
        }
        let mut spans = Vec::with_capacity(run.spans.len());
        for (id, span) in run.spans.into_iter().enumerate() {
            let mut fields = span.fields.0;
            if let Some(kind) = fields
                .get("family")
                .and_then(Value::as_u64)
                .and_then(|code| u16::try_from(code).ok())
                .and_then(FamilyKind::from_code)
            {
                let _ = fields.insert("family_name", format!("{kind:?}").into());
            }
            spans.push(SpanRecord {
                id,
                parent_id: span.parent_id,
                name: span.name,
                fields,
                enters: span.enters,
                self_ms: span.self_time.as_secs_f64() * 1e3,
                metrics: span.metrics.unwrap_or_default(),
            });
        }
        let prove_ms = elapsed.as_secs_f64() * 1e3;
        let covered_ms: f64 = top_level_spans.iter().map(|s| s.metrics.wall_ms).sum();
        Profile {
            spans,
            top_level_spans,
            prove_ms,
            unaccounted_ms: prove_ms - covered_ms,
            overlap_ms: overlap.as_secs_f64() * 1e3,
            timeline: run.timeline,
        }
    }
}

impl Profile {
    /// Extend a benchmark's existing JSON summary.
    pub fn add_to(&self, summary: &mut Value) -> Result<(), String> {
        if !(self.prove_ms > 0.0 && self.unaccounted_ms.abs() / self.prove_ms <= 0.05) {
            return Err(format!(
                "invalid span coverage: {} ms unaccounted out of {} ms (limit 5%)",
                self.unaccounted_ms, self.prove_ms
            ));
        }
        summary["span_process_counters"] = json!("inclusive, shared across concurrent spans");
        summary["spans"] = json!(self.spans);
        summary["top_level_spans"] = json!(self.top_level_spans);
        summary["prove_ms"] = json!(self.prove_ms);
        summary["unaccounted_ms"] = json!(self.unaccounted_ms);
        summary["overlap_ms"] = json!(self.overlap_ms);
        Ok(())
    }

    pub fn write_table(&self, out: &mut impl Write) -> FmtResult {
        writeln!(out, "   wall ms    self ms  enters  span")?;
        let mut children = HashMap::<_, Vec<_>>::new();
        for span in &self.spans {
            children.entry(span.parent_id).or_default().push(span);
        }
        let mut stack = vec![(None, 0)];
        while let Some((parent, indent)) = stack.pop() {
            if let Some(rows) = children.get(&parent) {
                for row in rows.iter().rev() {
                    stack.push((Some(row.id), indent + 2));
                }
            }
            if let Some(id) = parent {
                let row = &self.spans[id];
                write!(
                    out,
                    "{:10.3} {:10.3} {:7}  {:width$}{}",
                    row.metrics.wall_ms,
                    row.self_ms,
                    row.enters,
                    "",
                    row.name,
                    width = indent - 2
                )?;
                for key in ["family_name", "family", "kind", "opcode", "part"] {
                    if let Some(value) = row.fields.get(key) {
                        write!(out, " {key}={value}")?;
                    }
                }
                writeln!(out)?;
            }
        }
        writeln!(out, "{:10.3}                    overlap", self.overlap_ms)?;
        writeln!(
            out,
            "{:10.3}                    unaccounted",
            self.unaccounted_ms
        )
    }
}

#[cfg(all(test, feature = "test-utils"))]
mod tests;
