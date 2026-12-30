use super::{
    check, ComponentMapError, ZkLevel, ZkSite, ZkTraceRow, ZK_ADVISED_ROWS, ZK_ADVISED_SITES,
    ZK_COMMITTED_ROWS, ZK_COMMITTED_SHEETED_ROWS, ZK_COMMITTED_SHEETED_SITES, ZK_COMMITTED_SITES,
    ZK_SCHEDULED_SET,
};
use crate::whir::lanes::{CarryMode, LaneRows};

// keep: (e) a map that misses, repeats or swaps one record, has an empty row, meets a suite no record admits, or keeps a record's ID over a narrow fold, no queries, another row's carry, another row's geometry or another mode's carry refuses, and a two-sheet row checks against its sheets
#[test]
#[expect(
    clippy::expect_used,
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "a panic is how a test fails"
)]
fn a_missing_repeated_or_swapped_record_refuses() {
    let position = |log_T, level| {
        ZK_COMMITTED_SITES
            .iter()
            .position(|site| (site.log_T, site.level) == (log_T, level))
            .expect("a scheduled site")
    };
    let swap = |log_T: [u32; 2], level| {
        let (i, j) = (position(log_T[0], level), position(log_T[1], level));
        let mut sites = ZK_COMMITTED_SITES.to_vec();
        (sites[i].record, sites[j].record) = (sites[j].record, sites[i].record);
        sites
    };
    let mut missing = ZK_COMMITTED_SITES.to_vec();
    let site = missing.remove(position(1, 1));
    let repeated = [ZK_COMMITTED_SITES, &[site]].concat();
    // The level-4 pair is the one that a check of decreasing domains alone accepted.
    let (first, level4) = (swap([1, 2], 0), swap([28, 30], 4));
    let edit = |log_T, level, change: fn(&mut ZkLevel)| {
        let mut sites = ZK_COMMITTED_SITES.to_vec();
        let record = &mut sites[position(log_T, level)].record;
        change(record);
        let (size, wide) = (|x: u64| usize::try_from(x).unwrap(), |x: usize| x as u64);
        let lanes = record.lanes.as_mut().expect("private lanes");
        let (k, c) = (size(record.k.into()), size(record.c.into()));
        let rows = LaneRows::new(k, c, size(lanes.carry), size(record.q), lanes.last).unwrap();
        (lanes.a_used, lanes.m, lanes.p) = (wide(rows.a_used), wide(rows.m), wide(rows.p));
        (lanes.b, lanes.r, lanes.len) = (wide(rows.b), wide(rows.r), wide(rows.coefficients));
        sites
    };
    let narrow = edit(1, 1, |record| (record.k, record.c) = (2, 12));
    let unqueried = edit(1, 1, |record| record.q = 0);
    let mut recarried_rows = ZK_COMMITTED_ROWS.to_vec();
    recarried_rows[0].carry = ZK_COMMITTED_ROWS[1].carry;
    let mut recarried = ZK_COMMITTED_SITES.to_vec();
    recarried[position(1, 0)].record.lanes = ZK_COMMITTED_SITES[position(2, 0)].record.lanes;
    let as_17 = |mut site: ZkSite| {
        let record = &mut site.record;
        let ids = [
            Some(&mut record.id),
            record.predecessor.as_mut(),
            record.successor.as_mut(),
        ];
        ids.into_iter().flatten().for_each(|id| id.log_T = 17);
        ZkSite { log_T: 17, ..site }
    };
    let row_16 = ZK_COMMITTED_ROWS[15];
    let relabelled_rows: Vec<_> = ZK_COMMITTED_ROWS
        .iter()
        .map(|&row| match row.log_T {
            17 => ZkTraceRow {
                log_T: 17,
                ..row_16
            },
            _ => row,
        })
        .collect();
    let relabelled: Vec<_> = ZK_COMMITTED_SITES
        .iter()
        .filter(|site| site.log_T != 17)
        .copied()
        .chain(
            ZK_COMMITTED_SITES
                .iter()
                .filter(|site| site.log_T == 16)
                .copied()
                .map(as_17),
        )
        .collect();
    let empty = ZkTraceRow {
        log_T: u64::BITS - 1,
        levels: 0,
        ..ZK_COMMITTED_ROWS[0]
    };
    let empty_rows = [ZK_COMMITTED_ROWS, &[empty]].concat();
    let incompatible = |log_T, level| Err(ComponentMapError::Incompatible { log_T, level });
    let (sha3, unlisted) = (1, 3);
    let cases: [(&[ZkTraceRow], &[ZkSite], u16, _); 11] = [
        (ZK_COMMITTED_ROWS, ZK_COMMITTED_SITES, sha3, Ok(true)),
        (
            ZK_COMMITTED_ROWS,
            &missing,
            sha3,
            Err(ComponentMapError::Absent { log_T: 1, level: 1 }),
        ),
        (
            ZK_COMMITTED_ROWS,
            &repeated,
            sha3,
            Err(ComponentMapError::Ambiguous { log_T: 1, level: 1 }),
        ),
        (ZK_COMMITTED_ROWS, &first, sha3, incompatible(1, 0)),
        (ZK_COMMITTED_ROWS, &level4, sha3, incompatible(28, 4)),
        (
            &empty_rows,
            ZK_COMMITTED_SITES,
            sha3,
            Err(ComponentMapError::Absent {
                log_T: 63,
                level: 0,
            }),
        ),
        (
            ZK_COMMITTED_ROWS,
            ZK_COMMITTED_SITES,
            unlisted,
            incompatible(1, 0),
        ),
        (ZK_COMMITTED_ROWS, &narrow, sha3, incompatible(1, 1)),
        (ZK_COMMITTED_ROWS, &unqueried, sha3, incompatible(1, 1)),
        (&recarried_rows, &recarried, sha3, incompatible(1, 0)),
        (&relabelled_rows, &relabelled, sha3, incompatible(17, 0)),
    ];
    // A two-sheet row opens one more variable than the one-sheet row at its log T.
    let tables = (ZK_COMMITTED_SHEETED_ROWS, ZK_COMMITTED_SHEETED_SITES);
    let sheeted = |sheets| {
        check(
            tables,
            (CarryMode::Committed, sheets, false),
            ZK_SCHEDULED_SET,
            sha3,
            1 << 16,
        )
    };
    let check = |rows, sites, mode, suite| {
        check((rows, sites), (mode, 0, false), ZK_SCHEDULED_SET, suite, 2)
    };
    for (rows, sites, suite, expected) in cases {
        assert_eq!(check(rows, sites, CarryMode::Committed, suite), expected);
    }
    let advised = (ZK_ADVISED_ROWS, ZK_ADVISED_SITES);
    assert_eq!(
        check(advised.0, advised.1, CarryMode::Advised, sha3),
        Ok(true)
    );
    let committed = check(advised.0, advised.1, CarryMode::Committed, sha3);
    assert_eq!(committed, incompatible(1, 0));
    assert_eq!((sheeted(1), sheeted(0)), (Ok(true), incompatible(16, 0)));
}
