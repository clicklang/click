use crate::kernel::test_terms as roots;
// Scaling tests of `src/kernel/assumptions/condition_reasoning/order_paths.rs` (module `order_path_stored_key_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

fn var(id: u64) -> crate::kernel::KernelTerm {
    roots::int32_var(Variable(id))
}

fn order(
    context: PureFactContext,
    lower: crate::kernel::KernelTerm,
    upper: crate::kernel::KernelTerm,
) -> PureFactContext {
    context.assume_condition_field(roots::conditions::signed_less_equal(lower, upper), true)
}

/// A model of `depth` nested `Node`s around a variable.
fn tree_model(depth: u64) -> crate::kernel::AlgebraicTerm {
    use crate::kernel::{
        AlgebraicSchemas, AlgebraicTerm, AlgebraicTermNode, AlgebraicType, AlgebraicValue,
        AlgebraicValueType, AlgebraicVariantType,
    };
    let nominal = AlgebraicValueType::Algebraic {
        name: "Tree".into(),
        arguments: vec![],
    };
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "Empty".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Node".into(),
            fields: vec![nominal.clone()],
        },
    ]
    .into();
    let ty = AlgebraicType {
        rigid: false,
        name: "Tree".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from([(
            nominal, variants,
        )]))),
    };
    (0..depth).fold(
        AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(763_000)),
        },
        |inner, _| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Node".into(),
                fields: vec![AlgebraicValue::Algebraic(inner)],
            },
        },
    )
}

/// Each edge of the walk costs the same however large its endpoint terms
/// are: the walk follows the keys its index stored, and does not rebuild a
/// key from each endpoint it visits.
#[test]
fn order_path_edge_work_is_independent_of_endpoint_size() {
    let mut samples = Vec::new();
    for size in [4_u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        // A model accessor applied to a large model, as `size(tree)` is in the
        // rbtree proofs: keying it from its view re-interns the whole model.
        let large = roots::click_call(
            "model_size",
            vec![crate::kernel::PureFunctionArgument::algebraic(tree_model(
                size,
            ))],
            crate::kernel::DeclaredResultType::int32(),
        );
        let start = var(764_000);
        let middle = var(764_001);
        let index = var(764_002);
        let mut context = order(PureFactContext::new(), start.clone(), large.clone());
        context = order(context, large.clone(), middle.clone());
        context = order(context, middle.clone(), large);
        context = order(context, middle, index.clone());
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.has_exact_order_path_views(
                crate::kernel::MachineOperandView::Shared(&start),
                crate::kernel::MachineOperandView::Shared(&index),
                false,
            )
        });
        assert!(proved);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 + 8,
            "order walk work grew with its endpoint terms: {samples:?}"
        );
    }
}
