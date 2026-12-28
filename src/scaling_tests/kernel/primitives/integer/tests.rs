// Scaling tests of `src/kernel/primitives/integer.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn machine_interner_hits_advance_one_entry_and_drain_dead_operands() {
    let ty = MachineIntegerType::Int32;
    let intern = |table: &mut MachineIntegerInterner, i| {
        let term = roots::int32_literal(i);
        let (source, erased) = MachineIntegerSourceKey::shared_with_root(ty, &term);
        let key = MachineIntegerKey { ty, source };
        let fingerprint = key.fingerprint();
        table.intern(key, fingerprint, || MachineIntegerOperand::Shared {
            root: TypedRoot::new(term, erased),
            supplied_root: OnceLock::new(),
            application: OnceLock::new(),
        })
    };
    for count in [16, 64, 256] {
        let mut table = MachineIntegerInterner::default();
        let mut live = (0..count)
            .map(|i| intern(&mut table, i))
            .collect::<Vec<_>>();
        let first = table.cleanup_queue[0].1.clone();
        let second = table.cleanup_queue[1].1.clone();
        assert_eq!(intern(&mut table, 0).id(), live[0].id());
        assert!(table.cleanup_queue[0].1.ptr_eq(&second));
        assert!(table.cleanup_queue.back().unwrap().1.ptr_eq(&first));
        // The one live entry can end a sweep early once while the
        // dropped operands drain in batches of up to eight.
        live.truncate(1);
        for _ in 0..=count / 8 {
            assert_eq!(intern(&mut table, 0).id(), live[0].id());
        }
        assert_eq!(table.cleanup_queue.len(), 1);
        assert_eq!(table.values.values().map(Vec::len).sum::<usize>(), 1);
    }
}

#[test]
fn preparing_a_selected_machine_slot_ignores_other_arguments() {
    let mut samples = Vec::new();
    for size in [8, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let slots: Vec<_> = (0..size)
            .map(|i| {
                ApplicationSlot::scalar_fixture(crate::kernel::test_terms::int32_variable_value(
                    998900 + i,
                ))
            })
            .collect();
        let application = SharedPureApplication::retained_slot_fixture(
            "selected_word".into(),
            &slots,
            crate::kernel::DeclaredResultType::none(),
        );
        let index = application.arity() - 1;
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let root = application.common_argument(index).unwrap();
            assert!(
                matches!(root.node(), KernelTermNode::Variable(v) if *v == Variable(998900 + index as u64))
            );
            assert_eq!(application.common_argument(index), Some(root));
        });
        assert!(!application.has_native_call_output());
        let ApplicationArguments::Slots { slots, written, .. } = &application.0.arguments else {
            panic!("retained machine slots");
        };
        assert!(written.get().is_none());
        assert!(slots[..index].iter().all(
            |slot| matches!(slot, ApplicationSlot::Scalar { output, .. } if output.get().is_none())
        ));
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn exact_integer_numeric_work_has_explicit_size_scaling() {
    let mut additions = Vec::new();
    let mut products = Vec::new();
    for bits in [64usize, 128, 256, 512] {
        let magnitude = BigInt::one() << bits;
        let (sum, add_work) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::add(
                IntegerTerm::constant(magnitude.clone()),
                IntegerTerm::constant(-&magnitude - 7),
            )
        });
        assert_eq!(sum.as_const(), Some(&BigInt::from(-7)));
        let (product, product_work) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::multiply(
                IntegerTerm::constant(magnitude.clone()),
                IntegerTerm::constant(-&magnitude),
            )
        });
        assert_eq!(product.as_const(), Some(&-(BigInt::one() << (2 * bits))));
        additions.push(add_work);
        products.push(product_work);
    }
    for pair in additions.windows(2) {
        assert!(pair[1] > pair[0]);
        assert!(
            pair[1] <= 2 * pair[0] + 8,
            "addition charges linear numeric work"
        );
    }
    for pair in products.windows(2) {
        assert!(
            pair[1] > 3 * pair[0],
            "multiplication must not charge only operand lengths"
        );
        assert!(
            pair[1] <= 4 * pair[0] + 8,
            "the conservative product allowance scales by bit products"
        );
    }
}

#[test]
fn truncating_integer_congruence_visits_shared_nodes_once() {
    for depth in [2usize, 8, 32, 128] {
        let from: SharedIntegerTerm = IntegerTerm::var(Variable(84)).into();
        let to: SharedIntegerTerm = IntegerTerm::var(Variable(85)).into();
        let mut term = from.clone();
        for level in 0..depth {
            term = if level % 2 == 0 {
                IntegerTerm::TruncatingQuotient(term.clone(), term).into()
            } else {
                IntegerTerm::TruncatingRemainder(term.clone(), term).into()
            };
        }
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(term.clone(), term),
            true,
        );
        let (rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::substitute_integer_term_in_proposition(&goal, &from, &to).unwrap()
        });
        assert!(work <= 4 * depth + 8, "depth={depth}, work={work}");
        let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, right], true)) =
            &rewritten.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(left.id(), right.id());
        let mut node = left;
        for _ in 0..depth {
            let (left, right) = match node.as_ref() {
                IntegerTerm::TruncatingQuotient(a, b) | IntegerTerm::TruncatingRemainder(a, b) => {
                    (a, b)
                }
                _ => unreachable!(),
            };
            assert_eq!(left.id(), right.id());
            node = left;
        }
        assert_eq!(node, &to);
    }
}

#[test]
fn truncating_integer_constant_work_scales_with_operand_bits() {
    let mut work = Vec::new();
    for bits in [64usize, 128, 256, 512] {
        let a: BigInt = (BigInt::one() << bits) + 7;
        let b: BigInt = (BigInt::one() << (bits / 2)) + 1;
        let (_, charged) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::truncating_quotient(
                IntegerTerm::constant(a.clone()),
                IntegerTerm::constant(b.clone()),
            )
        });
        work.push(charged);
    }
    for pair in work.windows(2) {
        assert!(pair[1] > 3 * pair[0]);
        assert!(pair[1] <= 4 * pair[0] + 16);
    }
}

/// `n` observations of `int32` widenings of distinct `uint8` variables, and
/// the same observations read through rule W, each summed left to right.
fn widened_and_read_sums(n: u32) -> (SharedIntegerTerm, SharedIntegerTerm) {
    let mut widened: Option<SharedIntegerTerm> = None;
    let mut read: Option<SharedIntegerTerm> = None;
    for k in 0..n {
        let byte =
            roots::machine_variable(MachineIntegerType::UInt8, Variable(940_000 + u64::from(k)));
        let widening = roots::machine_cast(
            MachineIntegerType::UInt8,
            MachineIntegerType::Int32,
            byte.clone(),
        );
        let observed: SharedIntegerTerm = IntegerTerm::from_machine(
            MachineIntegerType::Int32,
            crate::kernel::MachineOperandView::Shared(&widening),
        )
        .expect("a widening has an observation")
        .into();
        let original: SharedIntegerTerm = IntegerTerm::from_machine(
            MachineIntegerType::UInt8,
            crate::kernel::MachineOperandView::Shared(&byte),
        )
        .expect("a byte has an observation")
        .into();
        assert_ne!(observed, original, "the observation keeps its widening");
        widened = Some(match widened {
            Some(sum) => IntegerTerm::Add(sum, observed).into(),
            None => observed,
        });
        read = Some(match read {
            Some(sum) => IntegerTerm::Add(sum, original).into(),
            None => original,
        });
    }
    (widened.expect("n > 0"), read.expect("n > 0"))
}

/// Rule W's reading of a term through its observations' widenings is
/// computed when each node is interned, from its children's readings, so
/// reading an `n`-term sum, and the identity, hash and order of a comparison
/// over it, cost no work at any size; building the sum costs the same work
/// per term at every size.
#[test]
fn widening_value_reading_is_computed_once_per_node() {
    use std::hash::{Hash, Hasher};
    let hash = |condition: &crate::kernel::StoredConditionTerm| {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        condition.hash(&mut state);
        state.finish()
    };
    let mut built = Vec::new();
    for n in [16u32, 64, 256, 1024] {
        let ((widened, read), work) =
            crate::instrumentation::measure_deterministic_work(|| widened_and_read_sums(n));
        built.push((n, work));
        let (reading, reading_work) =
            crate::instrumentation::measure_deterministic_work(|| widened.read_through());
        assert_eq!(reading, read, "n={n}");
        assert_eq!(reading_work, 0, "n={n}: the reading is a lookup");
        let bound = |value: SharedIntegerTerm| {
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(value, IntegerTerm::constant_i64(7).into())
        };
        let (written, stated) = (bound(widened.clone()), bound(read.clone()));
        let (same, identity_work) = crate::instrumentation::measure_deterministic_work(|| {
            written == stated
                && written.cmp(&stated) == std::cmp::Ordering::Equal
                && hash(&written) == hash(&stated)
        });
        assert!(same, "n={n}: one fact up to rule W");
        assert_eq!(identity_work, 0, "n={n}: identity reads cached readings");
    }
    assert!(
        built.iter().all(|(n, work)| *work <= 64 * *n as usize),
        "{built:?}"
    );
}

/// Each step between sizes costs the same work per added term.
fn assert_linear(costs: &[(u32, usize)]) {
    let rate = |(small, small_work): (u32, usize), (large, large_work): (u32, usize)| {
        assert!(large_work >= small_work, "{costs:?}");
        ((large_work - small_work) as f64) / f64::from(large - small)
    };
    let first = rate(costs[0], costs[1]);
    assert!(first >= 1.0, "{costs:?}");
    for pair in costs.windows(2).skip(1) {
        assert!((rate(pair[0], pair[1]) - first).abs() < 1e-9, "{costs:?}");
    }
}

/// The Integer engines read an observation through rule W at its atom, so
/// `sum(to_integer(widen(v_k))) == sum(to_integer(v_k))` is the trivial claim,
/// in work linear in the number of terms.
#[test]
fn widened_observations_are_one_affine_atom_with_their_operands() {
    let mut costs = Vec::new();
    for n in [16u32, 64, 256, 1024] {
        let (widened, read) = widened_and_read_sums(n);
        let equality = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(widened, read),
            true,
        );
        let (claim, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::proof::integer_arithmetic::integer_affine_claim(&equality)
        });
        let claim = claim.expect("an affine claim");
        assert!(claim.terms.is_empty(), "n={n}: {claim:?}");
        assert!(claim.constant.is_zero(), "n={n}");
        costs.push((n, work));
    }
    assert_linear(&costs);
}

#[test]
fn importing_an_opposite_numeric_reading_reuses_the_retained_word_dag() {
    for (signed, unsigned) in [
        (MachineIntegerType::Int32, MachineIntegerType::UInt32),
        (MachineIntegerType::Int64, MachineIntegerType::UInt64),
    ] {
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            use crate::kernel::test_terms::{binary, machine_variable};
            let mut root = machine_variable(signed, Variable(993281));
            for index in 0..size {
                root = binary(
                    signed,
                    MachineBinaryOp::Multiply,
                    root,
                    machine_variable(signed, Variable(993282 + index)),
                );
            }
            let original = SharedMachineIntegerTerm::from_shared(
                unsigned,
                root.with_machine_observation_type(unsigned),
            )
            .unwrap();
            let operand = original.shared_operand().unwrap();
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            // Checked scalar keys observe the retained root at the requested
            // signedness without walking the operand or writing a second tree.
            let (reinterpreted, work) = crate::instrumentation::measure_deterministic_work(|| {
                SharedMachineIntegerTerm::observe_shared_same_width(signed, operand).unwrap()
            });
            assert_eq!(reinterpreted.ty(), signed);
            assert!(work <= 3, "{signed:?} depth {size}: {work}");
            assert_eq!(
                reinterpreted.shared_operand().unwrap().node(),
                original.shared_operand().unwrap().node()
            );
            assert!(!reinterpreted.has_boxed_operand());
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }
}

#[test]
fn admitted_nested_word_call_probes_have_constant_work() {
    let format = MachineIntegerType::Int32;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let call = |name: &str, depth: usize| {
            let mut argument = WrittenWordSlot::untyped_call("leaf".into(), []);
            for _ in 0..depth {
                argument = WrittenWordSlot::untyped_call("inner".into(), [argument]);
            }
            KernelTerm::written_word_call(format, name.into(), [argument])
        };
        let others = (0..size)
            .map(|i| {
                let root = call(&format!("unrelated_{i}"), 1);
                SharedMachineIntegerTerm::from_selected_word_call(format, &root)
                    .expect("unrelated call")
            })
            .collect::<Vec<_>>();
        let hit = call("hit", size);
        let miss = call("miss", size);
        let lookup = |root: &KernelTerm| {
            SharedMachineIntegerTerm::existing_int32_nested_word_call(root)
                .expect("nested word call")
        };
        let witness =
            SharedMachineIntegerTerm::from_selected_word_call(format, &hit).expect("selected call");
        // Prepare the miss's own syntax outside the query as for the hit.
        assert!(lookup(&miss).is_none());
        let exports = KernelTermExport::machine_export_count();
        let ((found, absent), work) =
            crate::instrumentation::measure_deterministic_work(|| (lookup(&hit), lookup(&miss)));
        assert_eq!(found, Some(witness));
        assert!(absent.is_none());
        assert_eq!(work, 0, "depth and surrounding calls {size}");
        assert_eq!(exports, KernelTermExport::machine_export_count());
        assert!(!hit.node().written_call_has_native_output());
        assert!(!miss.node().written_call_has_native_output());
        assert_eq!(others.len(), size);
    }
}

#[test]
fn shared_call_argument_readers_keep_dags_through_collection_and_rewrite() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(998_720);
        let replacement_variable = Variable(998_721);
        let mut root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let argument = PureFunctionArgument::from(
                SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
            );
            let application =
                SharedPureApplication::intern("retained_argument".into(), vec![argument]);
            let original = IntegerTerm::PureFunctionApplication(application);
            let imported = KernelTermImport::default().integer(&original.clone().into());
            let KernelTermNode::Call { arguments, .. } = imported.node() else {
                panic!("common call");
            };
            assert_eq!(arguments[0], root);
            let source_root = crate::kernel::proof::term_rewrite::machine_variable_root(variable);
            let target_replacement =
                crate::kernel::proof::term_rewrite::machine_variable_root(replacement_variable);
            let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
                &source_root,
                &target_replacement,
            );
            let result = rewrite.term(&Term::Integer(original.into()));
            assert!(rewrite.refusal().is_none());
            let Term::Integer(result) = result else {
                panic!("Integer call");
            };
            let mut variables = BTreeSet::new();
            crate::kernel::reasoning::collect_shared_integer_term_variables(
                &result.into_shared(),
                &mut variables,
            );
            assert!(variables.contains(&replacement_variable));
            assert!(!variables.contains(&variable));
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1] <= pair[0] * 5 + 512,
            "retained call work: {samples:?}"
        );
    }
}

#[test]
fn repeated_call_payloads_share_identity_without_accumulating_versions() {
    for count in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut interner = PureApplicationInterner {
            buckets: HashMap::new(),
            cleanup: VecDeque::new(),
            next_id: 0,
        };
        let variable = Variable(998_730);
        let native = PureFunctionArgument::from(crate::kernel::test_terms::uint32_value(
            crate::kernel::test_terms::uint32_var(variable),
        ));
        let shared = PureFunctionArgument::from(
            SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::UInt32,
                KernelTerm::variable(KernelType::Program(ProgramType::UInt32), variable),
            )
            .unwrap(),
        );
        let original = interner.intern("same_call".into(), vec![native.clone()]);
        let mut versions = Vec::new();
        for index in 0..count {
            let argument = if index % 2 == 0 { &native } else { &shared };
            let (version, work) = crate::instrumentation::measure_deterministic_work(|| {
                interner.intern("same_call".into(), vec![argument.clone()])
            });
            assert_eq!(version.id(), original.id());
            assert_eq!(version.arguments(), std::slice::from_ref(argument));
            assert!(work < 32, "version {index}/{count}: {work}");
            versions.push(version);
        }
        assert_eq!(interner.buckets.values().map(Vec::len).sum::<usize>(), 1);
        assert_eq!(interner.cleanup.len(), 1);
    }
}

#[test]
fn wide_call_observation_uses_the_declared_result() {
    use MachineIntegerType::{Int128, UInt128};
    let _session = crate::kernel::VerificationSession::enter();
    for (declared, other) in [(Int128, UInt128), (UInt128, Int128)] {
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let root = KernelTerm::fixture_call(
                KernelType::Program(declared.program_type()),
                format!("wide_call_{declared:?}_{size}"),
                (0..size).map(KernelTerm::int32_literal).collect(),
            );
            let view = MachineOperandView::Shared(&root);
            let exact = view.observe(declared).expect("declared call result");
            let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(view.declared_call_at(declared));
                assert!(!view.declared_call_at(other));
                assert_eq!(view.observe(declared).as_ref(), Some(&exact));
                assert!(view.observe(other).is_none());
            });
            samples.push(cost);
        }
        assert!(samples.windows(2).all(|p| p[0] == p[1]), "{samples:?}");
    }
}

/// Interning an application charges for its own arguments. It charges the
/// same when another thread already holds an equal application, whose
/// argument key can then only be compared node by node.
#[test]
fn interning_an_application_charges_the_same_when_another_thread_holds_it() {
    use crate::kernel::{AlgebraicTerm, AlgebraicTermNode, AlgebraicType, AlgebraicValue};
    use crate::kernel::{AlgebraicValueType, AlgebraicVariantType};

    fn chain(depth: usize) -> SharedPureApplication {
        let nominal = AlgebraicValueType::application("HeldChain".into(), vec![]);
        let ty = AlgebraicType::test_definition(
            nominal.clone(),
            vec![
                AlgebraicVariantType {
                    name: "Empty".into(),
                    fields: vec![],
                },
                AlgebraicVariantType {
                    name: "Node".into(),
                    fields: vec![nominal],
                },
            ]
            .into(),
        );
        let constructor = |variant: &str, fields| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: variant.into(),
                fields,
            },
        };
        let mut value = constructor("Empty", vec![]);
        for _ in 0..depth {
            value = constructor("Node", vec![AlgebraicValue::Algebraic(value)]);
        }
        SharedPureApplication::intern(
            format!("held_chain_{depth}"),
            vec![PureFunctionArgument::Algebraic(value.into())],
        )
    }

    for depth in [8usize, 32, 128] {
        // The first call fills this thread's key memos.
        drop(chain(depth));
        let (_, alone) = crate::instrumentation::measure_deterministic_work(|| chain(depth));
        let held = std::thread::spawn(move || chain(depth)).join().unwrap();
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| chain(depth));
        assert_eq!(found.id(), held.id());
        assert_eq!(work, alone, "depth {depth}");
    }
}
