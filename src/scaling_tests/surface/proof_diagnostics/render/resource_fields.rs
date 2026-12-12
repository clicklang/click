#[test]
fn resource_renderers_only_observe_displayed_fields() {
    use crate::kernel::{RetainedProgramValue, StoredResourceField};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_099_853));
        let kind = LoadKind::of_type(ProgramType::Int32).unwrap();
        let point = ExecutionState::new().program_point();
        let last = RetainedProgramValue::from(crate::kernel::int32(OldMachineTerm::read_named(
            point, cell, kind,
        )));
        let visible = StoredResourceField::Input(AlgebraicValue::Program(crate::kernel::int32(
            OldMachineTerm::constant(7),
        )));
        let arguments = ResourceFieldValues::from_stored(
            std::iter::repeat_n(visible, size).chain([StoredResourceField::Program(last.clone())]),
        );
        let resource = Resource::Token {
            name: "items".into(),
            arguments,
        };
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut labels = MemoryStateLabels::default();
            let mut source = printer(&mut labels, Mode::Source);
            source.remaining = 6;
            let text = source.resource(&resource);
            assert!(text.contains("more arguments omitted"), "{text}");
            let mut trace = Renderer {
                output: String::new(),
                nodes: MAX_NODES - 6,
                depth: 0,
                truncated: false,
                labels: &mut labels,
                bound_names: Vec::new(),
                trace_facts: true,
            };
            trace.resource(&resource);
            assert!(trace.truncated);
        });
        assert!(!last.has_written_machine_output());
        samples.push(work);
    }
    assert_eq!(samples, [samples[0]; 3]);
}
