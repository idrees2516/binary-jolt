# This fork of Binary Jolt

This repository is a fork of [a16z/binary-jolt](https://github.com/a16z/binary-jolt) that
carries our lanes on top of the upstream history. The histories are shared: our first
commits sit directly on upstream's `Initial import of Binary Jolt`, and every upstream
release lands here as a merge commit on `main`. Nothing is rebased and nothing is forced.

## Remotes

| Remote | Repository | Role |
| --- | --- | --- |
| `origin` | `https://github.com/idrees2516/binary-jolt.git` | This fork. Public; our work and the merged upstream waves live here. |
| `upstream` | `https://github.com/a16z/binary-jolt.git` | a16z's Binary Jolt. Their `main` is the source of truth for their changes. |

## How their changes come in

**No automatic sync.** Nothing merges a16z's changes into this fork on a schedule —
there is no sync workflow and no bot. Upstream changes are integrated only when we
explicitly decide to take them, one picked change at a time, by hand. The fork is
therefore expected to sit some commits behind upstream's `main` at any time; the
behind-count in the branch banner is the pending backlog we choose from, not a fault.

The manual driver `scripts/sync-upstream.sh` is used only on demand:

```sh
bash scripts/sync-upstream.sh --status   # how far ahead/behind is upstream? (read-only)
bash scripts/sync-upstream.sh             # fetch, merge, quick check, push — run by hand only
bash scripts/sync-upstream.sh --no-push # merge and keep the result local
```

After a sync, the generated admission artifacts (the family-level inputs and the
soundness certificate) must be regenerated against the merged sources on a full host —
see `REPRODUCING.md`, "Regenerating the generated artifacts".

## How our changes flow out

`main` is public on `origin`, so a16z (or anyone) can consume our lanes as merge
candidates: the magnetar, router, SHRINCS, SHA-256, BEEP, WHIR-set-switch and Kestrel
lanes all live as ordinary commits on `main`. The lane branch `magnetar-flock` is kept
as a merge tip of the lane history and is updated with each upstream wave.

## Branch map

| Branch | Content |
| --- | --- |
| `main` | Upstream history + every one of our lanes, integrated. |
| `magnetar-flock` | The lane branch: the lane commits and the upstream waves merged in. |
| `upstream/*` | Read-only remote-tracking branches of a16z's repository. |

## Reproducibility

`REPRODUCING.md` is the entry point: pinned toolchain, locked dependencies, the exact
benchmark commands and the recorded results our reports cite.
