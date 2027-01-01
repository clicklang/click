// Scaling tests of function entry setup in
// `src/surface/lowering/resource_lowering.rs`: deterministic work measured
// at several input sizes. Included into its `scaling_tests` module; see
// "Scaling tests" in `docs/internals/testing.md`.

/// Inspect only the selected argument, stopping at the first quotient.
#[test]
fn division_in_an_argument_visits_only_its_written_operands() {
    use crate::instrumentation::measure_deterministic_work;
    let variable = || Box::new(SyntaxTerm::Binding("n".into()));
    for size in [8, 32, 64, 128] {
        let mut argument = SyntaxTerm::Remainder(variable(), variable());
        for _ in 0..size {
            argument = SyntaxTerm::Add(variable(), Box::new(argument));
        }
        let (has, work) = measure_deterministic_work(|| resource_argument_has_division(&argument));
        assert!(has);
        assert_eq!(work, 2 * size + 1);
        let early = SyntaxTerm::Divide(variable(), Box::new(argument));
        let (has, work) = measure_deterministic_work(|| resource_argument_has_division(&early));
        assert!(has);
        assert_eq!(work, 1);
    }
}

#[test]
fn an_observation_in_a_resource_calculation_stops_at_the_selected_call() {
    use crate::instrumentation::measure_deterministic_work;
    let call = || SyntaxTerm::Call {
        name: "key".into(),
        arguments: vec![SyntaxTerm::Binding("n".into())].into(),
    };
    for size in [8, 32, 64, 128] {
        let mut argument = call();
        for _ in 0..size {
            argument = SyntaxTerm::Multiply(
                Box::new(SyntaxTerm::Binding("n".into())),
                Box::new(argument),
            );
        }
        let (has, work) =
            measure_deterministic_work(|| resource_argument_needs_contract(&argument));
        assert!(has);
        assert_eq!(work, 2 * size + 1);
        let early = SyntaxTerm::Subtract(Box::new(call()), Box::new(argument));
        let (has, work) = measure_deterministic_work(|| resource_argument_needs_contract(&early));
        assert!(has);
        assert_eq!(work, 2);
    }
}

/// Entry setup takes each by-value argument's input object as a view of the
/// entry point (`design/point-named-reads.md`, F2): the setup operation's own
/// work, measured at 1, 8 and 64 by-value arguments, grows linearly. (The
/// whole verification of such a function grows faster; that growth is not
/// setup's.) Each size verifies a whole function, about 3s in a debug build,
/// so it runs nightly.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies three whole programs, about 3s in a debug build"]
fn entry_setup_work_per_by_value_argument_is_constant() {
    let measure = |count: usize| {
        let parameters = (0..count)
            .map(|index| format!("struct pair p{index}"))
            .collect::<Vec<_>>()
            .join(", ");
        let c_source = format!(
            "struct pair {{ uint32 a; uint32 b; }};\nuint32 first({parameters}) {{ return p0.a; }}\n"
        );
        let proof = format!(
            "verifying \"entry.c\";\nuint32 first({parameters}) {{\n    requires p0.a <= 1000u32;\n    ensures true;\n}}\n"
        );
        let (verified, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(&proof, &[("entry.c", c_source.as_str())])
        });
        verified.unwrap();
        let setups = events
            .iter()
            .filter_map(|event| match event {
                crate::instrumentation::VerificationEvent::OperationFinished {
                    name, work, ..
                } if name == "function entry setup" => Some(*work),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(!setups.is_empty(), "entry setup must be measured");
        setups.iter().max().copied().unwrap()
    };
    let work = [1usize, 8, 64].map(measure);
    eprintln!("entry setup work at 1/8/64 by-value arguments: {work:?}");
    assert!(
        work[0] > 0 && work[0] < work[1] && work[1] < work[2],
        "{work:?}"
    );
    let first = (work[1] - work[0]) / 7;
    let second = (work[2] - work[1]) / 56;
    assert!(
        second <= first * 2,
        "per-argument setup work grew from {first} (1 to 8) to {second} (8 to 64): {work:?}"
    );
}
