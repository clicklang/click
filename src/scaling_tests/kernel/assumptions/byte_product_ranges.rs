fn byte_product_variable(id: u64) -> crate::kernel::KernelTerm {
    crate::kernel::test_terms::int32_variable(id)
}

/// `defined(x * K)` as its range conjunction: the fact the pointer offset
/// `(char *)p + x * K` records, and the one a proof states.
fn defined_byte_product(id: u64, stride: u32) -> Proposition {
    let query = crate::kernel::machine_integer::definedness::OverflowQueryView::from_operands(
        MachineIntegerType::Int32,
        crate::kernel::machine_integer::Operation::Multiply,
        [
            &byte_product_variable(id),
            &crate::kernel::test_terms::int32_literal(stride),
        ]
        .map(MachineOperandView::Shared),
    )
    .expect("int32 product");
    let [upper, lower] = query.bounds();
    Proposition::And(Box::new(upper), Box::new(lower))
}

fn byte_product_offset(id: u64, stride: u32) -> crate::kernel::AddressOffset {
    crate::kernel::test_terms::scale_int32_root(
        crate::kernel::test_terms::int32_product(
            byte_product_variable(id),
            crate::kernel::test_terms::int32_literal(stride),
        ),
        1,
    )
}

/// Assuming that `x * 4` is defined joins its byte offset to element `x`
/// at stride four, with the same work however many unrelated products and
/// ranges were assumed before it. One bound alone joins nothing.
#[test]
fn an_assumed_byte_product_range_joins_its_offsets_without_reading_other_facts() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_proposition(defined_byte_product(860_000 + index, 4));
            let sum =
                crate::kernel::machine_integer::definedness::OverflowQueryView::from_operands(
                    MachineIntegerType::Int32,
                    crate::kernel::machine_integer::Operation::Add,
                    [
                        &byte_product_variable(870_000 + index),
                        &crate::kernel::test_terms::int32_literal(1),
                    ]
                    .map(MachineOperandView::Shared),
                )
                .expect("int32 sum");
            let [upper, lower] = sum.bounds();
            context =
                context.assume_proposition(Proposition::And(Box::new(upper), Box::new(lower)));
        }
        let bytes = byte_product_offset(1, 4);
        let elements = crate::kernel::test_terms::scale_int32_root(byte_product_variable(1), 4);
        let Proposition::And(upper, _) = defined_byte_product(1, 4) else {
            unreachable!()
        };
        let one_bound = context.clone().assume_proposition(*upper);
        assert!(
            !one_bound
                .equality_graph
                .are_offsets_equal(&bytes, &elements)
        );
        let (context, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.assume_proposition(defined_byte_product(1, 4))
        });
        assert!(context.equality_graph.are_offsets_equal(&bytes, &elements));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "unrelated facts changed the admission's work: {samples:?}"
    );
}
