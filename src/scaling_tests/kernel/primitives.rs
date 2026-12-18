// Scaling tests of `src/kernel/primitives.rs`: deterministic work measured at
// several input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// A `uint8` value `depth` additions deep over one variable.
fn deep_uint8_value(depth: u64) -> KernelTerm {
    use crate::kernel::test_terms as t;
    let format = MachineIntegerType::UInt8;
    let mut value = t::machine_variable(format, Variable(930_000));
    let one = t::machine_literal(format, 1);
    for _ in 0..depth {
        value = t::binary_root!(UInt8, Add, value, one.clone());
    }
    value
}

/// A native narrow comparison and the `int32` comparison of its widenings
/// are one fact (rule K8): equal, hashed alike and keyed alike. Deciding
/// that identity is one root match per side whatever the operands' size,
/// so its count of identity readings is the same at every size.
#[test]
fn narrow_comparison_identity_is_constant_in_operand_size() {
    use std::hash::{Hash, Hasher};
    let hash = |condition: &StoredConditionTerm| {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        condition.hash(&mut state);
        state.finish()
    };
    use crate::kernel::machine_integer::comparison::{FactOperand, fact_operand_identity_with};
    use crate::kernel::{MachineOperandView as V, test_terms as t};
    let format = MachineIntegerType::UInt8;
    let seven = t::machine_literal(format, 7);
    let mut counts = Vec::new();
    for depth in [16, 64, 256, 1024] {
        let value = deep_uint8_value(depth);
        let native = t::root_condition::written_comparison(
            format,
            CompareRelation::LessThan,
            [&value, &seven],
        );
        let promoted = crate::kernel::machine_integer::comparison::narrow_comparison_as_int32(
            native.producer_view(),
        )
        .expect("a native narrow comparison has a promoted spelling");
        assert!(
            matches!(
                promoted.producer_view().comparison(),
                Some((MachineIntegerType::Int32, _, _))
            ),
            "depth={depth}: {promoted:?}"
        );
        COMPARISON_IDENTITY_VISITS.with(|visits| visits.set(0));
        assert_eq!(native, promoted, "depth={depth}");
        assert_eq!(
            native.cmp(&promoted),
            std::cmp::Ordering::Equal,
            "depth={depth}"
        );
        let visits = COMPARISON_IDENTITY_VISITS.with(std::cell::Cell::get);
        assert_eq!(hash(&native), hash(&promoted), "depth={depth}");
        for field in [&native, &promoted] {
            assert!(
                !field.root().unwrap().has_cached_machine_leaf(),
                "ordering or hashing exported a comparison at depth {depth}",
            );
            let (ty, relation, operands) = field.producer_view().comparison().unwrap();
            let (identity_format, [left, right]) =
                fact_operand_identity_with(ty, relation, operands, V::written_word32);
            assert_eq!(identity_format, format, "depth={depth}");
            assert_eq!(relation, CompareRelation::LessThan, "depth={depth}");
            assert!(
                matches!(left, FactOperand::Term(V::Shared(root)) if root == &value),
                "depth={depth}"
            );
            assert!(matches!(right, FactOperand::Value(7)), "depth={depth}");
        }
        counts.push(visits);
    }
    // Two comparisons, each read once per equality and once per order.
    assert!(
        counts.iter().all(|&count| count == counts[0] && count <= 4),
        "identity readings by depth: {counts:?}"
    );
}

/// An algebraic read's stand-in decodes at its own type
/// (`LoadKind::Algebraic`), so building one interns the type. A type that is
/// not a plain rigid name (an instance with arguments, an enum) is found by
/// its name's candidates, never by scanning every type the process has
/// interned: the work to find it, and to build the stand-in, is the same
/// however many other such types are interned.
#[test]
fn structural_type_lookup_and_algebraic_stand_in_do_not_scan_registered_types() {
    let _session = crate::kernel::VerificationSession::enter();
    let instance = |name: String| {
        let value = AlgebraicValueType::application(name, vec![AlgebraicValueType::Integer]);
        let variants = Arc::from([AlgebraicVariantType {
            name: "Only".to_string(),
            fields: vec![],
        }]);
        Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            value.clone(),
            variants,
        )])))
        .resolve(&value)
        .unwrap()
    };
    let target = instance("scaling::structural_target".into());
    let target_name = TypeParameterName::of(&target);
    let memory = intern_memory(SymbolicMemory::new());
    let point = ProgramPoint::at(&memory);
    let pointer = Address::symbolic(Variable(930_100));
    let mut counts = Vec::new();
    for size in [16, 256, 4096] {
        for index in 0..size {
            TypeParameterName::of(&instance(format!("scaling::structural_{size}_{index}")));
        }
        let (stand_in, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(TypeParameterName::of(&target), target_name);
            assert!(TypeParameterName::carries(&target));
            AlgebraicTermNode::written_memory_read(&point, &pointer, &target)
        });
        assert_eq!(
            stand_in.written_read_parts().2,
            LoadKind::Algebraic(target_name)
        );
        counts.push(work);
    }
    assert!(
        counts.iter().all(|&count| count == counts[0]),
        "work by registered structural types: {counts:?}"
    );
}

/// Enums of one name with different variants are different types, and a
/// program may intern many of them. A lookup is one probe of the type itself:
/// finding an interned type and admitting a new one each charge the same,
/// however many same-name types earlier programs interned, so the charge is
/// the same cold or warm.
#[test]
fn same_name_structural_lookup_charge_is_flat() {
    let _session = crate::kernel::VerificationSession::enter();
    let variant = |name: String| {
        let value = AlgebraicValueType::application("scaling::same_name_enum".to_string(), vec![]);
        let variants = Arc::from([AlgebraicVariantType {
            name,
            fields: vec![],
        }]);
        Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            value.clone(),
            variants,
        )])))
        .resolve(&value)
        .unwrap()
    };
    let target = variant("Target".into());
    let mut charges = Vec::new();
    let mut interned = 0;
    for size in [0, 16, 64, 256] {
        for index in interned..size {
            TypeParameterName::of(&variant(format!("Other{index}")));
        }
        interned = size;
        let fresh = variant(format!("Fresh{size}"));
        let (miss, miss_work) =
            crate::instrumentation::measure_deterministic_work(|| TypeParameterName::of(&fresh));
        let (hit, hit_work) =
            crate::instrumentation::measure_deterministic_work(|| TypeParameterName::of(&fresh));
        assert_eq!(hit, miss);
        let (_, target_work) =
            crate::instrumentation::measure_deterministic_work(|| TypeParameterName::of(&target));
        charges.push((miss_work, hit_work, target_work));
    }
    assert!(
        charges
            .iter()
            .all(|&(miss, hit, target)| miss == charges[0].0 && hit == miss && target == miss),
        "(miss, hit, target) charges by interned same-name types: {charges:?}"
    );
}

/// Opaque exception values keep their type at every call/throw boundary.
/// Both existing and newly admitted rigid names use the name index.
#[test]
fn rigid_type_lookup_is_indexed_in_registered_types() {
    let target = TypeParameterName::intern("scaling::opaque_exception_target");
    for size in [0, 16, 64, 256] {
        for index in 0..size {
            TypeParameterName::intern(&format!("scaling::opaque_unrelated_{size}_{index}"));
        }
        let fresh = AlgebraicType::parameter(format!("scaling::opaque_fresh_{size}"));
        let ((found, missing), work) = crate::instrumentation::measure_deterministic_work(|| {
            let found = TypeParameterName::of(&target.algebraic_type());
            assert!(TypeParameterName::carries(&target.algebraic_type()));
            let missing = TypeParameterName::carries(&fresh);
            let admitted = TypeParameterName::of(&fresh);
            assert_eq!(TypeParameterName::of(&fresh), admitted);
            (found, missing)
        });
        assert_eq!(found, target);
        assert!(!missing);
        assert_eq!(work, 5, "registered growth={size}");
    }
}

/// The condition side index orders its keys by a hash first. A lookup that
/// misses charges no work, and a hit charges one walk of the key it finds,
/// whatever the depth of the stored keys. The keys share every operator and
/// differ only in their innermost leaf, the last place a structural walk of
/// two keys would reach.
#[test]
fn condition_side_index_lookups_charge_only_the_key_found() {
    use crate::kernel::assumptions::NumericWordKey;
    use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
    let mut hits = Vec::new();
    for depth in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let side = |leaf: u64| {
            use crate::kernel::test_terms as roots;
            let mut root = roots::int32_variable(931_000 + leaf);
            for _ in 0..depth {
                root = roots::int32_add(root, roots::int32_literal(1));
            }
            NumericWordKey::Compound(ScalarStorageKey::shared(&root))
        };
        let key = |leaf: u64| ConditionMatchKey::Equal([side(leaf), side(leaf + 1_000)]);
        let index = (0..64).fold(ConditionSideIndex::default(), |index, leaf| {
            index.with_inserted(key(leaf), Default::default())
        });
        let probes = (64..96).map(key).collect::<Vec<_>>();
        let (found, missing) = crate::instrumentation::measure_deterministic_work(|| {
            probes
                .iter()
                .filter(|probe| index.get(probe).is_some())
                .count()
        });
        assert_eq!(found, 0, "depth {depth}: no probe is filed");
        assert_eq!(
            missing, 0,
            "depth {depth}: 32 missing lookups charge {missing}"
        );
        let probe = key(5);
        let (found, hit) =
            crate::instrumentation::measure_deterministic_work(|| index.get(&probe).is_some());
        assert!(found, "depth {depth}: a rebuilt key is found");
        hits.push((depth, hit));
    }
    assert!(
        hits.iter().all(|&(depth, hit)| hit <= 4 * depth + 16),
        "one hit charges one walk of the key found: {hits:?}"
    );
}
