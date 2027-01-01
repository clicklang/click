use super::*;
use crate::instrumentation::measure_deterministic_work;

/// The same field can occur in several variants. Cycles and obligations
/// arriving in a different order still cost at most a constant per edge.
#[test]
fn structural_cleanup_propagates_over_each_owning_edge_boundedly() {
    let id = a::TypeDeclId::from_usize;
    for count in [16, 64, 256] {
        let mut owners = BTreeMap::new();
        for i in 0..count {
            owners.insert(id(i), vec![id((i + 1) % count), id((i + 2) % count)]);
        }
        owners.insert(id(count), vec![id(count + 1)]);
        let mut types = DropTypes::default();
        types.0.entry(id(0)).or_default().method = Method::Record;
        types.0.entry(id(count / 2)).or_default().fields = Fields::Place;
        types.0.entry(id(count - 1)).or_default().fields = Fields::Value;
        let (_, work) = measure_deterministic_work(|| types.propagate(&owners));
        assert!((2 * count..=7 * count).contains(&work), "{count}: {work}");
        for i in 0..count {
            assert!(types.needs_record_method(id(i)));
            assert_eq!(
                types.record(id(i)).unwrap(),
                RecordDrop::Glue { has_drop: i == 0 }
            );
        }
        assert!(types.record(id(count + 1)).is_err());
    }
}

#[test]
fn record_cleanup_selection_ignores_unrelated_types() {
    let id = a::TypeDeclId::from_usize;
    for count in [16, 64, 256] {
        let mut types = DropTypes::default();
        for i in 0..count {
            types.0.entry(id(i)).or_default().fields = Fields::Value;
        }
        types.0.entry(id(0)).or_default().method = Method::Record;
        types.0.entry(id(count)).or_default().method = Method::Enum;
        let (_, work) = measure_deterministic_work(|| {
            assert_eq!(
                types.record(id(0)).unwrap(),
                RecordDrop::Glue { has_drop: true }
            );
            assert_eq!(types.record(id(count - 1)).unwrap(), RecordDrop::Value);
            assert!(types.has_value_glue(id(count)));
            assert!(types.record(id(count)).is_err());
            assert!(types.record(id(count + 1)).is_err());
        });
        assert_eq!(work, 5);
    }
}

/// A use may precede the declaration exposing its parameter, and the same
/// declaration may expose that slot in every variant. Opaque slots stay hidden.
#[test]
fn exposing_a_parameter_delivers_each_inline_use_once() {
    let ty = a::Ty::new(a::TyKind::Scalar(a::ScalarTy::Bool));
    let id = a::TypeDeclId::from_usize;
    let slot = a::TypeVarId::from_usize(0);
    for count in [16, 64, 256] {
        let mut fields = InlineFields::default();
        let (_, work) = measure_deterministic_work(|| {
            for i in 0..count {
                fields.supply((id(0), slot), (id(i), &ty));
                fields.supply((id(1), slot), (id(i), &ty));
            }
            for i in 0..count {
                fields.expose((id(0), slot));
                fields.supply((id(0), slot), (id(i), &ty));
            }
        });
        assert_eq!(fields.pending.len(), 2 * count);
        assert_eq!(fields.waiting.len(), 1);
        assert_eq!(work, 5 * count);
    }
}
