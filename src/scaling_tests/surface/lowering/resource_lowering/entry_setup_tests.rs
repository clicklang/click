// Scaling tests of function entry setup in
// `src/surface/lowering/resource_lowering.rs`: deterministic work measured
// at several input sizes. Included into its `scaling_tests` module; see
// "Scaling tests" in `docs/internals/testing.md`.

/// Entry setup takes each by-value argument's input object as a view of the
/// entry point (`design/point-named-reads.md`, F2): the work a proof does
/// per such argument is the same however many arguments come before it.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: verifies three whole programs, about 4s in a debug build"]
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
            "verifying \"entry.c\";\nuint32 first({parameters}) {{\n    requires p0.a <= 1000u32;\n    ensures result == p0.a;\n}}\n"
        );
        let (verified, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::surface::verify_c_sources(&proof, &[("entry.c", c_source.as_str())])
        });
        verified.unwrap();
        work
    };
    // The first verification in a session also pays for one-time setup.
    measure(1);
    let work = [1usize, 8, 64].map(measure);
    eprintln!("entry setup work at 1/8/64 by-value arguments: {work:?}");
    assert!(work[0] < work[1] && work[1] < work[2], "{work:?}");
    let first = (work[1] - work[0]) / 7;
    let second = (work[2] - work[1]) / 56;
    assert!(
        second <= first * 2,
        "per-argument entry work grew from {first} (1 to 8) to {second} (8 to 64): {work:?}"
    );
}
