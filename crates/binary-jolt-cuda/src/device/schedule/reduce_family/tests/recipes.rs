use super::*;

fn mixed() -> Case {
    let rows = table_rows(11, 1);
    let mut fixed = read(
        rect(0, 0, 7, 12),
        vec![
            Window::Table(fields(1, 16)),
            Window::Eq(vec![F128::zero(), F128::one(), F128::zero(), F128::one()]),
            Window::Eq(fields(2, 11)),
        ],
    );
    fixed.omitted = vec![32, 47];
    let large = read(
        rect(0, 0, 6, 11),
        vec![
            Window::Table(fields(3, 64)),
            Window::AffineEq {
                point: fields(4, 10),
                constant: field(5),
            },
            Window::Eq(fields(6, 1)),
        ],
    );
    let singleton = read(rect(16, 37, 4, 0), vec![Window::Table(fields(7, 16))]);
    let mut claims = claims(vec![fixed, large, singleton], &rows);
    let cancel = read(rect(64, 16, 6, 2), vec![Window::Table(fields(8, 256))]);
    let zero = read(
        rect(128, 0, 6, 0),
        vec![Window::Table(vec![F128::zero(); 64])],
    );
    claims.push(TensorClaim {
        reads: vec![cancel.clone(), cancel, zero],
        value: F128::zero(),
    });
    let member = FamilyMember::draw(claims, 11, 1, 1, &mut tape()).unwrap();
    batch(11, rows, member)
}

fn cases() -> impl Iterator<Item = (Case, FamilyProgram)> {
    [
        (mixed(), false),
        (placement_case(10, 63, 1 << 10), true),
        (case(13, 1, 11), false),
    ]
    .into_iter()
    .map(|(case, advised)| {
        let program = recipe_program(&case, advised);
        if case.log_t == 11 {
            let banks = program.banks();
            assert!(banks.iter().any(|bank| bank.slot_bits == 10));
            assert!(banks.iter().any(|bank| bank.log_rows == 0));
            assert!(banks.iter().filter(|bank| bank.source == 0).count() >= 3);
            assert!(program.consts().len() < 64 << 10);
        }
        (case, program)
    })
}

// keep: (d) device bank construction preserves the CPU receipt on factored and full M banks
#[test]
#[ignore = "device suite: requires CUDA device 0"]
fn device_family_recipes_match_dense_rounds() {
    for (case, program) in cases() {
        device::device_matches_program(&case, &program);
    }
}
