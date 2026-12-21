use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::kernel::equality_graph::EqualityGraph;
use crate::kernel::{AlgebraicValueType as Ty, PackageOperation as Op, VerificationSession};

fn option(key: Ty) -> AlgebraicType {
    AlgebraicType::test_definition(
        Ty::application("Option".into(), vec![key.clone()]),
        vec![
            AlgebraicVariantType {
                name: "None".into(),
                fields: vec![],
            },
            AlgebraicVariantType {
                name: "Some".into(),
                fields: vec![key],
            },
        ]
        .into(),
    )
}

fn variable(ty: AlgebraicType, id: u64) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::Variable(Variable(id)),
    }
}

fn apply(ty: AlgebraicType, op: Op, operand: AlgebraicTerm) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::Package {
            operation: op,
            operand: Box::new(AlgebraicValue::Algebraic(operand)),
        },
    }
}

fn pack(payload: AlgebraicTerm) -> AlgebraicTerm {
    apply(
        AlgebraicType::any(),
        Op::Pack(option(payload.algebraic_type.value_type())),
        payload,
    )
}

fn quote(key: Ty) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: AlgebraicType::type_value(),
        node: AlgebraicTermNode::TypeValue(key),
    }
}

#[test]
fn recovering_under_an_open_tag_never_merges_unlike_fields() {
    let _session = VerificationSession::enter();
    let (t, u) = (
        AlgebraicType::parameter("T".into()),
        AlgebraicType::parameter("U".into()),
    );
    let (x, y, z) = (
        variable(t.clone(), 1),
        variable(u.clone(), 2),
        variable(t.clone(), 3),
    );
    let mut graph = EqualityGraph::default();
    graph.add_algebraic_equality(&pack(x.clone()), &pack(y.clone()));
    assert!(graph.are_algebraic_equal(&quote(t.value_type()), &quote(u.value_type())));
    assert!(!graph.are_algebraic_equal(&x, &z));
    graph.add_algebraic_equality(&pack(y), &pack(z.clone()));
    assert!(graph.are_algebraic_equal(&x, &z));
}

#[test]
fn pack_formation_rejects_a_fabricated_tag_and_keeps_open_observations() {
    let _session = VerificationSession::enter();
    let (t, u) = (
        AlgebraicType::parameter("T".into()),
        AlgebraicType::parameter("U".into()),
    );
    let (a, b) = (option(t.value_type()), option(u.value_type()));
    let x = KernelTermImport::default().algebraic(&variable(t, 1));
    assert!(KernelTerm::package(&AlgebraicType::any(), &Op::Pack(b.clone()), x.clone()).is_none());
    let packed =
        KernelTerm::package(&AlgebraicType::any(), &Op::Pack(a.clone()), x.clone()).unwrap();
    let symbolic = KernelTerm::package(&b, &Op::Project, packed.clone()).unwrap();
    assert!(matches!(
        symbolic.node(),
        KernelTermNode::Package {
            operation: Op::Project,
            ..
        }
    ));
    // A call with either kind of argument can itself return a machine
    // integer. The argument bridge must preserve the logical operand.
    for term in [&packed, &symbolic, &KernelTerm::type_value(u.value_type())] {
        let argument = KernelTermExport::default().argument(term).unwrap();
        assert_eq!(&KernelTermImport::default().argument(&argument), term);
    }
    let hit = KernelTerm::package(&a, &Op::Project, packed).unwrap();
    let KernelTermNode::Constructor(some) = hit.node() else {
        panic!("Some")
    };
    assert_eq!(some.variant, "Some");
    assert_eq!(&*some.fields, std::slice::from_ref(&x));
}

#[test]
fn typed_package_lookups_are_independent_of_other_tags_and_equalities() {
    let samples = [16, 64, 256].map(|n| {
        let _session = VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let package = |id| variable(AlgebraicType::any(), id);
        let tag = |id| apply(AlgebraicType::type_value(), Op::Tag, package(id));
        let t = AlgebraicType::parameter("T".into());
        let key = t.value_type();
        let payload = variable(t, 10000);
        let (_, build) = measure_deterministic_work(|| {
            for i in 0..n {
                let other = variable(AlgebraicType::parameter(format!("U{i}")), 1000 + i);
                graph.add_algebraic_equality(&package(2000 + i), &pack(other));
                graph.add_algebraic_equality(&package(i), &package(i + 1));
            }
        });
        let mut fork = graph.clone();
        fork.add_algebraic_equality(&package(n), &pack(payload.clone()));
        let observed = apply(option(key.clone()), Op::Project, package(0));
        let some = AlgebraicTerm {
            algebraic_type: option(key.clone()),
            node: AlgebraicTermNode::Constructor {
                variant: "Some".into(),
                fields: vec![AlgebraicValue::Algebraic(payload)],
            },
        };
        let (_, lookup) = measure_deterministic_work(|| {
            assert!(fork.are_algebraic_equal(&tag(0), &quote(key.clone())));
            assert!(fork.are_algebraic_equal(&observed, &some));
            assert!(!graph.are_algebraic_equal(&observed, &some));
            assert!(!graph.are_algebraic_equal(&tag(0), &quote(key)));
        });
        (build, lookup)
    });
    assert!(
        samples
            .windows(2)
            .all(|w| w[0].0 > 0 && w[1].0 <= 5 * w[0].0 && w[0].1 > 0 && w[0].1 == w[1].1),
        "{samples:?}"
    );
}
