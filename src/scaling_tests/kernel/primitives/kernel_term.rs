use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::test_terms as roots;

/// A hit advances cleanup even when no more nodes are inserted, with a
/// single visit to the queue regardless of the unrelated live population.
#[test]
fn interner_hits_advance_one_cleanup_entry() {
    for count in [16, 64, 256] {
        let mut interner = Interner::default();
        let key = |i: usize| {
            NodeKey::new(
                KernelType::Integer,
                KernelTermNode::IntegerLiteral(i.into()),
            )
        };
        let live = (0..count)
            .map(|i| interner.intern(key(i)))
            .collect::<Vec<_>>();
        let first = interner.cleanup[0].1.clone();
        let second = interner.cleanup[1].1.clone();
        assert_eq!(interner.intern(key(0)), live[0]);
        assert!(interner.cleanup[0].1.ptr_eq(&second));
        assert!(interner.cleanup.back().unwrap().1.ptr_eq(&first));
    }
}

/// Live entries never need a bucket probe, even on a miss or when all
/// fingerprints collide. The removal callback receives only the dead node.
#[test]
fn cleanup_only_probes_dead_entries() {
    for count in [16, 64, 256] {
        let live: Vec<_> = (0..count).map(Arc::new).collect();
        let mut queue: VecDeque<_> = live.iter().map(|item| (7, Arc::downgrade(item))).collect();
        for hit in [true, false] {
            sweep_interner(&mut queue, hit, |_, _| panic!("visited live bucket"));
        }
        // One rotation for the hit and eight for the miss.
        assert!(queue[0].1.ptr_eq(&Arc::downgrade(&live[9])));
        let expired = Arc::downgrade(&Arc::new(-1));
        queue.push_front((7, expired.clone()));
        let mut probes = 0;
        sweep_interner(&mut queue, true, |key, node| {
            probes += 1;
            assert_eq!(key, 7);
            assert!(node.ptr_eq(&expired));
        });
        assert_eq!(probes, 1);
        assert_eq!(queue.len(), live.len());

        // Exercise the actual removal with the same fingerprint on both
        // sides of a dead entry. Its live neighbours must stay interned.
        queue.push_front((7, expired.clone()));
        let mut buckets = crate::id_hash::U64Map::default();
        let mut bucket: Vec<_> = live.iter().map(Arc::downgrade).collect();
        bucket.insert(1, expired);
        buckets.insert(7, bucket);
        let last = lookup_and_cleanup(&mut buckets, &mut queue, 7, |value| *value == count - 1);
        assert!(Arc::ptr_eq(&last.unwrap(), live.last().unwrap()));
        assert_eq!(buckets[&7].len(), live.len());
        assert!(buckets[&7].iter().all(|node| node.strong_count() > 0));
    }
}

#[test]
fn interner_cleanup_drains_replaced_terms() {
    let live_count = 768;
    for rounds in [200, 2_000] {
        let mut interner = Interner::default();
        let mut intern = |value: usize| {
            interner.intern(NodeKey::new(
                KernelType::Integer,
                KernelTermNode::IntegerLiteral(value.into()),
            ))
        };
        let live: Vec<_> = (1..=live_count).map(&mut intern).collect();
        for value in (live_count + 1)..=(live_count + rounds) {
            // The second insertion can replace a dead value before the
            // cleanup cursor reaches its key.
            for _ in 0..2 {
                drop(intern(value));
                for _ in 0..40 {
                    assert_eq!(intern(1), live[0]);
                }
            }
        }
        drop(live);

        let sentinel = intern(0);
        // Traverse the full queue after dropping the old live terms.
        for _ in 0..live_count + 2 * rounds {
            assert_eq!(intern(0), sentinel);
        }
        assert_eq!(interner.terms.len(), 1, "rounds={rounds}");
        assert_eq!(
            interner.terms.values().flatten().count(),
            1,
            "rounds={rounds}"
        );
        assert_eq!(interner.cleanup.len(), 1, "rounds={rounds}");
    }
}

#[test]
fn a_dead_term_releases_its_children_before_any_cleanup() {
    // A later verification run must not meet a term, or the readings cached
    // on it, that only a dead entry of an earlier run retains.
    for width in [8, 64, 512] {
        let mut interner = Interner::default();
        let mut intern = |node| interner.intern(NodeKey::new(KernelType::Integer, node));
        let children: Vec<_> = (0..width)
            .map(|value: usize| intern(KernelTermNode::IntegerLiteral((value + 1_000_000).into())))
            .collect();
        let weak: Vec<_> = children.iter().map(KernelTerm::downgrade).collect();
        let parents: Vec<_> = children
            .iter()
            .map(|child| {
                intern(KernelTermNode::IntegerOperation {
                    operator: KernelIntegerOperator::Negate,
                    arguments: vec![child.clone()],
                })
            })
            .collect();
        drop(children);
        assert!(weak.iter().all(|child| child.upgrade().is_some()));
        drop(parents);
        assert!(
            weak.iter().all(|child| child.upgrade().is_none()),
            "width={width}"
        );
    }
}

#[test]
fn shared_term_bridges_visit_nodes_once_beside_unrelated_terms() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(900_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 32, 64, 128] {
            let mut source: SharedIntegerTerm = IntegerTerm::Variable(Variable(901_000)).into();
            for _ in 0..size {
                source = IntegerTerm::Add(source.clone(), source).into();
            }
            let ((imported, restored), work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    let imported = KernelTermImport::default().integer(&source);
                    let restored = KernelTermExport::default().integer(&imported).unwrap();
                    (imported, restored)
                });
            assert_eq!(restored, source);
            assert_eq!(imported.ty(), &KernelType::Integer);
            assert!(
                work <= 12 * (size + 1),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn machine_term_bridge_is_linear_in_explicit_tree_size() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(920_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut bits = roots::int32_var(Variable(921_000));
            for i in 0..size {
                bits = roots::binary(
                    MachineIntegerType::Int32,
                    match i % 3 {
                        0 => MachineBinaryOp::Add,
                        1 => MachineBinaryOp::ShiftLeft,
                        _ => MachineBinaryOp::ShiftRight,
                    },
                    bits,
                    roots::int32_literal(1),
                );
            }
            let source = PureFunctionArgument::from(roots::int32_value(bits));
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let term = KernelTermImport::default().argument(&source);
                KernelTermExport::default().argument(&term).unwrap()
            });
            assert_eq!(restored, source);
            assert!(
                work <= 8 * (size + 1),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn specialized_cast_bridge_is_linear_beside_unrelated_terms() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(930_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut bits = roots::uint32_var(Variable(931_000));
            for _ in 0..size {
                bits = roots::legacy_cast(
                    MachineCastSpelling::UInt32From64,
                    roots::legacy_cast(MachineCastSpelling::UInt64From32, bits),
                );
            }
            let source = PureFunctionArgument::from(roots::uint32_value(bits));
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let term = KernelTermImport::default().argument(&source);
                KernelTermExport::default().argument(&term).unwrap()
            });
            assert_eq!(restored, source);
            // Two unary casts per level, one leaf; import, intern and export
            // each charge constant work per explicit node.
            assert!(
                work <= 8 * (2 * size + 1),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn machine_observation_bridge_scales_with_its_explicit_operand() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(940_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut bits = roots::int32_var(Variable(941_000));
            for _ in 0..size {
                bits = roots::binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    bits,
                    roots::int32_literal(1),
                );
            }
            let machine = roots::shared_machine(MachineIntegerType::Int32, bits);
            let source: SharedIntegerTerm = IntegerTerm::Machine(machine.clone()).into();
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let term = KernelTermImport::default().integer(&source);
                drop(source);
                KernelTermExport::default().integer(&term).unwrap()
            });
            assert!(
                matches!(restored.as_ref(), IntegerTerm::Machine(actual) if actual.id() == machine.id())
            );
            assert!(
                work <= 8 * (size + 2),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn integer_conversion_bridge_scales_with_shared_operand() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(950_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut value: SharedIntegerTerm = IntegerTerm::Variable(Variable(951_000)).into();
            for _ in 0..size {
                value = IntegerTerm::Add(value.clone(), value).into();
            }
            let source = PureFunctionArgument::from(roots::int32_value(roots::integer_to_machine(
                MachineIntegerType::Int32,
                value,
            )));
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let term = KernelTermImport::default().argument(&source);
                KernelTermExport::default().argument(&term).unwrap()
            });
            assert_eq!(restored, source);
            assert!(
                work <= 12 * (size + 2),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn boolean_conversion_bridge_is_linear_in_explicit_conditions() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(962_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut condition = crate::kernel::StoredConditionTerm::variable(Variable(963_000));
            for _ in 0..size {
                condition = crate::kernel::StoredConditionTerm::boolean_if_raw(
                    crate::kernel::StoredConditionTerm::variable(Variable(963_001)),
                    condition,
                    crate::kernel::StoredConditionTerm::constant(false),
                );
            }
            let source = PureFunctionArgument::from(roots::int32_value(
                KernelTerm::bool_cast(MachineIntegerType::Int32, condition.kernel_operand())
                    .unwrap(),
            ));
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let term = KernelTermImport::default().argument(&source);
                KernelTermExport::default().argument(&term).unwrap()
            });
            assert_eq!(restored, source);
            assert!(
                work <= 24 * (size + 2),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn integer_comparison_storage_preserves_shared_operands() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(965_000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut value: SharedIntegerTerm = IntegerTerm::Variable(Variable(966_000)).into();
            for _ in 0..size {
                value = IntegerTerm::Add(value.clone(), value).into();
            }
            let ((term, restored), work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    let source = crate::kernel::IntegerComparisonOperator::GreaterEqual
                        .written(value.clone(), value.clone());
                    let term = source.root().unwrap().clone();
                    drop(source);
                    let restored = KernelTermExport::stored_condition(&term).unwrap();
                    (term, restored)
                });
            assert_eq!(restored.root(), Some(&term));

            let (operator, restored_operands) =
                crate::kernel::machine_integer::comparison::written_integer_comparison(
                    restored.producer_view(),
                )
                .unwrap();
            assert_eq!(
                operator,
                crate::kernel::IntegerComparisonOperator::GreaterEqual
            );
            assert_eq!(restored_operands, [value.clone(), value]);
            assert!(
                work <= 24 * (size + 2),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn observing_every_shared_machine_prefix_does_not_materialize_operands() {
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(951000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let format = MachineIntegerType::Int64;
            let mut term =
                KernelTerm::variable(KernelType::Program(ProgramType::Int64), Variable(952000));
            let mut retained = Vec::new();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    // The boxed expansion would double at every level. Both
                    // observation construction and its Integer bridge must
                    // retain handles, including after bridge memo reset.
                    term = KernelTerm::arithmetic_binary(
                        format,
                        MachineBinaryOp::Add,
                        [term.clone(), term.clone()],
                    )
                    .unwrap();
                    let observation =
                        SharedMachineIntegerTerm::from_shared(format, term.clone()).unwrap();
                    let source: SharedIntegerTerm =
                        IntegerTerm::Machine(observation.clone()).into();
                    let common = KernelTermImport::default().integer(&source);
                    drop(source);
                    clear_machine_observation_memo();
                    let restored = KernelTermExport::default().integer(&common).unwrap();
                    let IntegerTerm::Machine(actual) = restored.as_ref() else {
                        panic!("machine observation");
                    };
                    assert_eq!(actual.id(), observation.id());
                    assert!(actual.value_reading().is_none());
                    assert!(!actual.has_boxed_operand());
                    retained.push(restored);
                }
            });
            assert!(
                work <= 20 * size,
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn machine_root_checking_views_keep_shared_prefixes_unboxed() {
    let mut baseline = Vec::new();
    for unrelated in [0, 128, 512, 2048] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut costs = Vec::new();
        let _ambient = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Integer, Variable(955000 + i)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let format = MachineIntegerType::Int64;
            // Build a fresh selected chain for each sample so the ambient
            // roots are the only source of potential work differences.
            let mut term = KernelTerm::variable(
                KernelType::Program(ProgramType::Int64),
                Variable(960000 + 1024 * unrelated + size as u64),
            );
            let mut retained = Vec::new();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    term = KernelTerm::arithmetic_binary(
                        format,
                        MachineBinaryOp::Add,
                        [term.clone(), term.clone()],
                    )
                    .unwrap();
                    let observation =
                        SharedMachineIntegerTerm::from_shared(format, term.clone()).unwrap();
                    let source = IntegerTerm::Machine(observation.clone());
                    let exact =
                        crate::kernel::machine_integer::identity::mathematical(&source).unwrap();
                    assert_eq!(exact.0, format);
                    assert_eq!(
                        crate::kernel::machine_integer::identity::additive_mathematical(&source),
                        Some(exact)
                    );
                    assert!(
                        crate::kernel::machine_integer::bounds::operation_bound(&observation, true)
                            .is_none()
                    );
                    let range =
                        crate::kernel::machine_integer::range::range_fact(&observation, true);
                    assert!(
                        crate::kernel::proof::integer_arithmetic::integer_affine_claim(&range)
                            .is_some()
                    );
                    let quotient = KernelTerm::intern(
                        KernelType::Program(format.program_type()),
                        KernelTermNode::MachineBinary {
                            format,
                            operator: MachineBinaryOp::Divide,
                            arguments: [term.clone(), roots::int64_literal(2)],
                        },
                    );
                    let quotient = SharedMachineIntegerTerm::from_shared(format, quotient).unwrap();
                    for upper in [false, true] {
                        assert!(
                            crate::kernel::machine_integer::bounds::operation_bound(
                                &quotient, upper
                            )
                            .is_some()
                        );
                    }
                    assert!(!quotient.has_boxed_operand());
                    assert!(!observation.has_boxed_operand());
                    retained.push(source);
                }
            });
            costs.push((size, work));
        }
        for [(small, small_work), (large, large_work)] in costs.array_windows() {
            assert!(
                large_work * small * 4 <= small_work * large * 5,
                "{costs:?}"
            );
        }
        if unrelated == 0 {
            baseline = costs;
        } else {
            // Bounded interner upkeep can keep a handful of temporary
            // checking results live across samples. Their memo hits may
            // save a few units independently of the ambient roots.
            assert!(
                costs
                    .iter()
                    .zip(&baseline)
                    .all(|((_, work), (_, reference))| work.abs_diff(*reference) <= 16),
                "unrelated={unrelated}: {costs:?}, baseline={baseline:?}"
            );
        }
    }
}

#[test]
fn retained_load_terms_grow_without_rewalking_states_or_prior_arithmetic() {
    for unrelated in [0, 128, 512] {
        let mut memory = SymbolicMemory::new();
        for index in 0..unrelated {
            memory = memory.with_block(format!("unrelated-read-{index}"), 4);
        }
        let memory = intern_memory(memory);
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let mut root =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(993200));
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for index in 0..size {
                    let leaf = roots::read_word(
                        ProgramPoint::at(&memory),
                        Box::new(Address::symbolic(Variable(993201 + index))),
                        LoadKind::Int32,
                    );
                    assert!(matches!(leaf.node(), KernelTermNode::MemoryLoad { .. }));
                    root = KernelTerm::arithmetic_binary(
                        MachineIntegerType::Int32,
                        MachineBinaryOp::Add,
                        [root.clone(), leaf],
                    )
                    .unwrap();
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(
                work <= 8 * size as usize,
                "size={size} unrelated={unrelated} work={work}"
            );
            samples.push(work);
        }
        for pair in samples.windows(2) {
            assert!(pair[1] <= pair[0] * 5, "{samples:?}");
        }
    }
}

#[test]
fn retained_named_reads_do_not_rewalk_their_address_on_each_import() {
    let _session = crate::kernel::VerificationSession::enter();
    for size in [16, 64, 256] {
        let mut offset = AddressOffset::variable(Variable(993500));
        for index in 0..size {
            offset =
                AddressOffset::raw_add(offset, AddressOffset::variable(Variable(993501 + index)));
        }
        let raw = crate::kernel::test_terms::read_word(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(Address::new(
                AddressBase::Symbolic(Variable(993499)),
                offset,
            )),
            LoadKind::Int32,
        );
        let (name, _) = crate::kernel::test_terms::name_integer_read(&raw);
        let expected =
            crate::kernel::eval::registered_scalar_read_term(&name, MachineIntegerType::Int32)
                .unwrap();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                assert_eq!(
                    crate::kernel::eval::registered_scalar_read_term(
                        &name,
                        MachineIntegerType::Int32
                    )
                    .unwrap(),
                    expected,
                );
            }
        });
        assert!(work <= 3 * size as usize, "size={size} work={work}");
    }
}

#[test]
fn shared_read_selection_reuses_growing_arithmetic_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = roots::read_word(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(Address::symbolic(Variable(994110))),
            LoadKind::Int32,
        );

        let mut root = leaf.clone();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::arithmetic_binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                )
                .unwrap();
                let reads = crate::kernel::shared_machine_read_leaves(&root, || {
                    crate::instrumentation::record_deterministic_work(1);
                    true
                })
                .unwrap();
                assert_eq!(reads.len(), 1);
                assert_eq!(reads.get(&leaf.id()), Some(&leaf));
                let uses = crate::kernel::shared_machine_read_uses(&root, Some(4), || {
                    crate::instrumentation::record_deterministic_work(1);
                    true
                })
                .unwrap();
                assert_eq!(uses.len(), 1);
                assert_eq!(uses.get(&(leaf.id(), Some(4))), Some(&leaf));
            }
        });
        assert!(work <= 16 * size + 8, "size={size} work={work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn nested_read_address_import_is_linear_beside_unrelated_memory() {
    for unrelated in [0, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        for index in 0..unrelated {
            memory = memory.store(
                Address::symbolic(Variable(997000 + index)),
                crate::kernel::test_terms::int32_literal_value(index as u32),
            );
        }
        let memory = intern_memory(memory);
        for depth in [16, 64, 256] {
            let address = |index| {
                Address::new(
                    AddressBase::Symbolic(Variable(996999)),
                    crate::kernel::test_terms::scaled_int32_root(index, 4),
                )
            };
            let mut index = crate::kernel::test_terms::int32_literal(0);
            for _ in 1..depth {
                index = crate::kernel::test_terms::int32_read(
                    ProgramPoint::at(&memory),
                    address(index),
                );
            }
            let raw = crate::kernel::WrittenMachineRead::named(
                ProgramPoint::at(&memory),
                Box::new(address(index)),
                LoadKind::Int32,
            );
            let exports = KernelTermExport::machine_export_count();
            let (term, work) = crate::instrumentation::measure_deterministic_work(|| {
                raw.producer(MachineIntegerType::Int32)
            });
            assert!(matches!(term.node(), KernelTermNode::MemoryLoad { .. }));
            assert_eq!(term.read_for_output().as_ref(), Some(&raw));
            assert!(!term.has_exported_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(
                work <= 5 * depth + 5,
                "depth={depth}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

#[test]
fn conditional_observation_retyping_preserves_guard_and_branches_without_expanding_dags() {
    let _session = crate::kernel::VerificationSession::enter();
    let unsigned = MachineIntegerType::UInt32;
    let signed = MachineIntegerType::Int32;
    let a = Variable(995910);
    let b = Variable(995911);
    let guard = roots::conditions::unsigned_less_equal(roots::uint32_var(a), roots::uint32_var(b));
    let original = roots::machine_if(&guard, roots::uint32_var(a), roots::uint32_var(b));
    let expected = roots::int32_if(&guard, roots::int32_var(a), roots::int32_var(b));
    assert_eq!(original.with_machine_observation_type(signed), expected);
    assert_eq!(expected.with_machine_observation_type(unsigned), original);
    let guard = guard.kernel_operand();
    for size in [16, 64, 256] {
        let mut root = original.clone();
        for _ in 0..size {
            root = KernelTerm::machine_if_shared(unsigned, [guard.clone(), root.clone(), root]);
        }
        let exports = KernelTermExport::machine_export_count();
        let (signed_root, work) = crate::instrumentation::measure_deterministic_work(|| {
            root.with_machine_observation_type(signed)
        });
        assert!(work <= 3 * (size + 1), "size={size}, work={work}");
        let (_, repeated) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(root.with_machine_observation_type(signed), signed_root);
        });
        assert_eq!(repeated, 0);
        assert_eq!(signed_root.with_machine_observation_type(unsigned), root);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn shared_read_descriptor_identity_does_not_expand_offset_dags() {
    use std::hash::{Hash, Hasher};
    let _session = crate::kernel::VerificationSession::enter();
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| {
                KernelTerm::variable(
                    KernelType::Program(ProgramType::Int32),
                    Variable(1017500 + i),
                )
            })
            .collect::<Vec<_>>();
        let memory = intern_memory(SymbolicMemory::new());
        for size in [16, 64, 256] {
            let mut offset = KernelAddressOffset::Constant(0).into_shared().unwrap();
            for _ in 0..size {
                offset = KernelAddressOffset::Add([offset.clone(), offset])
                    .into_shared()
                    .unwrap();
            }
            let address = SharedAddress::new(
                SharedAddressBase::new(AddressBase::Symbolic(Variable(1017100))),
                offset,
            );
            let exports = KernelTermExport::machine_export_count();
            let ((first, second), work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    let first = KernelTerm::shared_scalar_read_descriptor(
                        MachineIntegerType::Int32,
                        &crate::kernel::ProgramPoint::at(&memory),
                        &address,
                        LoadKind::Int32,
                    );
                    let second = KernelTerm::shared_scalar_read_descriptor(
                        MachineIntegerType::Int32,
                        &crate::kernel::ProgramPoint::at(&memory),
                        &address,
                        LoadKind::Int32,
                    );
                    let mut hasher = std::collections::hash_map::DefaultHasher::new();
                    first.hash(&mut hasher);
                    second.hash(&mut hasher);
                    let _ = hasher.finish();
                    (first, second)
                });
            assert_eq!(first, second);
            assert!(first.0.machine_leaf.0.get().is_none());
            assert!(
                work <= 64,
                "size={size}, unrelated={unrelated}, work={work}"
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn repeated_scalar_read_imports_reuse_live_address_components() {
    let _session = crate::kernel::VerificationSession::enter();
    for size in [16, 64, 256] {
        let mut index =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1017900));
        for _ in 0..size {
            index = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [index.clone(), index],
            );
        }
        let pointer = Address::new(
            AddressBase::Concrete("shared-read-hot".into()),
            AddressOffset::int32_scaled(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, index).unwrap(),
                4,
            ),
        );
        let memory = intern_memory(SymbolicMemory::new());
        let retained = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &crate::kernel::ProgramPoint::at(&memory),
            &pointer,
            LoadKind::Int32,
        )
        .unwrap();
        for unrelated in [0, 128, 512] {
            let _unrelated = (0..unrelated)
                .map(|n| {
                    KernelAddressOffset::Variable(Variable(1017901 + n))
                        .into_shared()
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let exports = KernelTermExport::machine_export_count();
            let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::scalar_read_descriptor(
                    MachineIntegerType::Int32,
                    &crate::kernel::ProgramPoint::at(&memory),
                    &pointer,
                    LoadKind::Int32,
                )
                .unwrap()
            });
            assert_eq!(again, retained);
            assert!(work <= 24, "size={size} unrelated={unrelated} work={work}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(again.0.machine_leaf.0.get().is_none());
        }
    }
}

#[test]
fn pointer_read_roots_and_handoffs_do_not_expand_defining_address_dags() {
    let _session = crate::kernel::VerificationSession::enter();
    for unrelated in [0, 128, 512] {
        let mut memory = SymbolicMemory::new();
        for n in 0..unrelated {
            memory = memory.with_block(format!("pointer-read-unrelated-{n}"), 8);
        }
        let memory = intern_memory(memory);
        let value = Pointer::new(
            Address::symbolic(Variable(1018100)),
            ProgramType::Int32.ptr(),
        )
        .into_shared();
        for size in [16, 64, 256] {
            let mut offset = KernelAddressOffset::Constant(0).into_shared().unwrap();
            for _ in 0..size {
                offset = KernelAddressOffset::Add([offset.clone(), offset])
                    .into_shared()
                    .unwrap();
            }
            let address = SharedAddress::new(
                SharedAddressBase::new(AddressBase::Symbolic(Variable(1018101))),
                offset,
            );
            let exports = KernelTermExport::machine_export_count();
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                let root = KernelTerm::shared_pointer_read(
                    value.clone(),
                    crate::kernel::ProgramPoint::at(&memory),
                    address.clone(),
                );
                assert_eq!(
                    root,
                    KernelTerm::shared_pointer_read(
                        value.clone(),
                        crate::kernel::ProgramPoint::at(&memory),
                        address.clone()
                    )
                );
                let mut carried = crate::kernel::ExecutionValue::from(root.clone());
                for _ in 0..32 {
                    carried = carried.clone();
                }
                assert_eq!(carried.shared(), Some(&root));
                root
            });
            assert!(root.0.argument_leaf.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 32, "size={size} unrelated={unrelated} work={work}");
        }
    }
}

#[test]
fn formed_pointer_roots_keep_prepared_displacement_dags() {
    let _session = crate::kernel::VerificationSession::enter();
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|n| {
                KernelTerm::shared_pointer_value(
                    Pointer::new(
                        Address::symbolic(Variable(1022100 + n)),
                        ProgramType::Int32.ptr(),
                    )
                    .into_shared(),
                )
            })
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut offset = KernelAddressOffset::Constant(0).into_shared().unwrap();
            for _ in 0..size {
                offset = KernelAddressOffset::Add([offset.clone(), offset])
                    .into_shared()
                    .unwrap();
            }
            let source = Pointer::new(
                Address::symbolic(Variable(1022700)),
                ProgramType::Int32.ptr(),
            )
            .into_shared();
            let mut payload = source.node().clone();
            payload.address = SharedAddress::new(payload.address.block(), offset);
            payload.provenance = payload.address.clone();
            let payload = SharedPointer::new(payload);
            let exports = KernelTermExport::machine_export_count();
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                let root = KernelTerm::shared_pointer_value(payload.clone());
                assert_eq!(root, KernelTerm::shared_pointer_value(payload.clone()));
                let mut value = crate::kernel::ExecutionValue::from(root.clone());
                for _ in 0..32 {
                    value = value.clone();
                }
                assert_eq!(value.shared(), Some(&root));
                root
            });
            assert!(root.0.argument_leaf.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 32, "size={size} unrelated={unrelated} work={work}");
        }
    }
}

#[test]
fn pointer_arithmetic_roots_retain_operand_and_result_dags() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Pointer::new(
        Address::symbolic(Variable(1023100)),
        ProgramType::Int32.ptr(),
    )
    .into_shared();
    let base_root = KernelTerm::shared_pointer_value(base.clone());
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|n| {
                KernelTerm::variable(
                    KernelType::Program(ProgramType::Int32),
                    Variable(1023101 + n),
                )
            })
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut index =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1023700));
            for _ in 0..size {
                index = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [index.clone(), index],
                );
            }
            let mut payload = base.node().clone();
            payload.address = SharedAddress::new(
                payload.address.block(),
                KernelAddressOffset::Int32Scaled {
                    value: index.clone(),
                    byte_width: 4,
                }
                .into_shared()
                .unwrap(),
            );
            let payload = SharedPointer::new(payload);
            let exports = KernelTermExport::machine_export_count();
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                let operands = [base_root.clone(), index.clone()];
                let root = KernelTerm::shared_pointer_arithmetic(
                    MachineBinaryOp::Add,
                    4,
                    operands.clone(),
                    payload.clone(),
                );
                assert_eq!(
                    root,
                    KernelTerm::shared_pointer_arithmetic(
                        MachineBinaryOp::Add,
                        4,
                        operands,
                        payload.clone()
                    )
                );
                let mut value = crate::kernel::ExecutionValue::from(root.clone());
                for _ in 0..32 {
                    value = value.clone();
                }
                assert_eq!(value.shared(), Some(&root));
                root
            });
            let KernelTermNode::PointerArithmetic { operands, .. } = root.node() else {
                panic!("arithmetic");
            };
            assert_eq!(operands[1], index);
            assert!(root.0.argument_leaf.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 32, "size={size} unrelated={unrelated} work={work}");
        }
    }
}

#[test]
fn pointer_numeric_observations_retain_prepared_dags_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(1024200)),
        ProgramType::Int32.ptr(),
    )
    .into_shared();
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|n| {
                KernelTerm::variable(
                    KernelType::Program(ProgramType::Int32),
                    Variable(1024201 + n),
                )
            })
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut index =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1024800));
            for _ in 0..size {
                index = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [index.clone(), index],
                );
            }
            let address = SharedAddress::new(
                pointer.node().address.block(),
                KernelAddressOffset::Int32Scaled {
                    value: index,
                    byte_width: 4,
                }
                .into_shared()
                .unwrap(),
            );
            let exports = KernelTermExport::machine_export_count();
            let (numeric, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::shared_pointer_address_observation(
                    MachineIntegerType::UInt64,
                    address.clone(),
                    AddressObjectClass::NONE,
                )
            });
            assert!(
                matches!(numeric.node(), KernelTermNode::IntegerAddress { address: a, .. } if a == &address)
            );
            assert!(numeric.0.machine_leaf.0.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 48, "size={size} unrelated={unrelated} work={work}");
        }
    }
}

#[test]
fn pointer_call_handoffs_retain_prepared_argument_dags() {
    let _session = crate::kernel::VerificationSession::enter();
    let value = Pointer::new(
        Address::symbolic(Variable(1025200)),
        ProgramType::Int32.ptr(),
    )
    .into_shared();
    let memory = intern_memory(SymbolicMemory::new());
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|n| KernelTerm::variable(KernelType::Integer, Variable(1025201 + n)))
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let mut argument =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1025800));
            for _ in 0..size {
                argument = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [argument.clone(), argument],
                );
            }
            let exports = KernelTermExport::machine_export_count();
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                let call = KernelTerm::fixture_call(
                    KernelType::Program(ProgramType::Int32.ptr()),
                    "pointer_select".into(),
                    vec![argument.clone()],
                );
                KernelTerm::shared_pointer_call(call, value.clone())
            });
            let KernelTermNode::PointerCall { call, .. } = root.node() else {
                panic!("pointer call")
            };
            let KernelTermNode::Call { arguments, .. } = call.node() else {
                panic!("call")
            };
            assert_eq!(arguments[0], argument);
            assert!(root.0.argument_leaf.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(work <= 48, "size={size} unrelated={unrelated} work={work}");
            let (reference, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::shared_array_reference(
                    Some(crate::kernel::ProgramPoint::at(&memory)),
                    root.clone(),
                    ProgramType::Int32,
                )
                .unwrap()
            });
            let KernelTermNode::ArrayReference { pointer, .. } = reference.node() else {
                panic!("array argument")
            };
            assert_eq!(pointer, &root);
            assert!(reference.0.argument_leaf.get().is_none());
            assert!(root.0.argument_leaf.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(
                work <= 16,
                "size={size} unrelated={unrelated} array work={work}"
            );
        }
    }
}

#[test]
fn boolean_guard_views_do_not_export_growing_prefixes() {
    for unrelated in [0, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let _unrelated = (0..unrelated)
            .map(|i| KernelTerm::variable(KernelType::Bool, Variable(965_000 + i)))
            .collect::<Vec<_>>();
        let yes = KernelTerm::intern(KernelType::Bool, KernelTermNode::BoolLiteral(true));
        let no = KernelTerm::intern(KernelType::Bool, KernelTermNode::BoolLiteral(false));
        for size in [16, 64, 256] {
            let mut guard = KernelTerm::variable(KernelType::Bool, Variable(966_000));
            for _ in 0..size {
                guard = KernelTerm::intern(
                    KernelType::Bool,
                    KernelTermNode::If {
                        arguments: [guard, yes.clone(), no.clone()],
                    },
                );
            }
            let arm = roots::int32_literal(1);
            let root = KernelTerm::intern(
                KernelType::Program(ProgramType::Int32),
                KernelTermNode::If {
                    arguments: [guard.clone(), arm.clone(), arm.clone()],
                },
            );
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    let (view, arms) = MachineOperandView::Shared(&root)
                        .conditional_view()
                        .unwrap();
                    assert!(matches!(view, BooleanOperandView::Shared(value) if value == &guard));
                    let [_, yes, no] = view.conditional().unwrap();
                    assert_eq!(yes.constant(), Some(true));
                    assert_eq!(no.constant(), Some(false));
                    assert!(matches!(arms[0], MachineOperandView::Shared(value) if value == &arm));
                }
            });
            assert_eq!(
                work, 0,
                "borrowed inspection: size={size}, unrelated={unrelated}"
            );
        }
    }
}

#[test]
fn boolean_dependency_walk_visits_shared_connectives_once() {
    for size in [16, 64, 256] {
        let atom = KernelTerm::variable(KernelType::Bool, Variable(967_000));
        let mut root = atom.clone();
        for _ in 0..size {
            root = KernelTerm::intern(
                KernelType::Bool,
                KernelTermNode::BoolEqual {
                    arguments: [root.clone(), root],
                },
            );
        }
        let (count, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut count = 0;
            BooleanOperandView::Shared(&root).for_each_dependency_leaf(|leaf| {
                assert!(matches!(leaf, BooleanOperandView::Shared(value) if value == &atom));
                count += 1;
            });
            count
        });
        assert_eq!(count, 1);
        assert_eq!(work, size + 1);
    }
}

#[test]
fn growing_common_boolean_comparisons_keep_operands_shared() {
    use crate::kernel::assumptions::boolean_operands_equal_with_load_atoms;
    use crate::kernel::{BooleanOperandView as B, KernelTermNode};
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let read = |block: &str| {
            let memory = crate::kernel::intern_memory(
                crate::kernel::SymbolicMemory::new().with_block(block, 16),
            );
            let pointer = Address::new(block.into(), AddressOffset::constant(0));
            roots::int32_read(ProgramPoint::at(&memory), pointer)
        };
        let mut left = read("bool-left");
        let mut right = read("bool-right");
        let zero = roots::machine_literal(format, 0);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                for root in [&mut left, &mut right] {
                    *root = KernelTerm::machine_binary_shared(
                        format,
                        MachineBinaryOp::Add,
                        [root.clone(), root.clone()],
                    );
                }
                let comparison = |root: KernelTerm| {
                    KernelTerm::intern(
                        KernelType::Bool,
                        KernelTermNode::BoolCompare {
                            format,
                            relation: CompareRelation::LessThan,
                            arguments: [root, zero.clone()],
                        },
                    )
                };
                let l = comparison(left.clone());
                let r = comparison(right.clone());
                assert!(boolean_operands_equal_with_load_atoms(
                    B::Shared(&l),
                    B::Shared(&r),
                    &|_, _| true
                ));
                assert!(!boolean_operands_equal_with_load_atoms(
                    B::Shared(&l),
                    B::Shared(&r),
                    &|_, _| false
                ));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}

#[test]
fn common_boolean_identity_visits_shared_connectives_once() {
    use crate::kernel::BooleanOperandView as B;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let atom = |format| {
            KernelTermImport::default().stored_condition(
                &crate::kernel::StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    [
                        roots::view(&roots::machine_variable(format, Variable(964_099))),
                        roots::view(&roots::machine_literal(format, 1)),
                    ],
                ),
            )
        };
        let mut left = atom(MachineIntegerType::Int32);
        let mut right = atom(MachineIntegerType::UInt32);
        for _ in 0..size {
            left = KernelTerm::intern(
                KernelType::Bool,
                KernelTermNode::BoolEqual {
                    arguments: [left.clone(), left],
                },
            );
            right = KernelTerm::intern(
                KernelType::Bool,
                KernelTermNode::BoolEqual {
                    arguments: [right.clone(), right],
                },
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(B::Shared(&left).syntax_equal(B::Shared(&right)));
        });
        assert!(work <= size * 3 + 20, "{size}: {work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn boolean_substitution_retains_shared_connective_prefixes() {
    for size in [16, 64, 256] {
        let variable = Variable(968_000);
        let mut root = KernelTerm::variable(KernelType::Bool, variable);
        for _ in 0..size {
            root = KernelTerm::intern(
                KernelType::Bool,
                KernelTermNode::BoolEqual {
                    arguments: [root.clone(), root],
                },
            );
        }
        let (mut rewritten, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                &root,
                variable,
                &crate::kernel::test_terms::int32_literal(1),
            )
            .unwrap()
        });
        assert!(work <= 12 * (size + 1), "size={size}, work={work}");
        for _ in 0..size {
            let KernelTermNode::BoolEqual { arguments } = rewritten.node() else {
                panic!("unfolded equality")
            };
            assert_eq!(arguments[0], arguments[1]);
            rewritten = arguments[0].clone();
        }
        // An Int32 word is not a typed Bool literal. Preserve the native
        // truth conversion, including its explicit UInt8 comparison.
        let word = crate::kernel::test_terms::int32_literal(1)
            .with_machine_observation_type(crate::kernel::MachineIntegerType::UInt8);
        let expected = crate::kernel::KernelTerm::nonzero_byte(word);
        assert_eq!(rewritten, expected);
    }
}

#[test]
fn boolean_substitution_reuses_overlapping_arithmetic_operands() {
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let source = Variable(971_150);
        let mut word = KernelTerm::variable(KernelType::Program(format.program_type()), source);
        let factor = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(971_151),
        );
        let zero = roots::machine_literal(format, 0);
        let mut condition = KernelTerm::boolean_literal(true);
        for _ in 0..size {
            word = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Multiply,
                [word, factor.clone()],
            );
            let atom = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessThan,
                [word.clone(), zero.clone()],
            );
            condition = KernelTerm::boolean_equal_raw([condition, atom]);
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let result =
                crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                    &condition,
                    source,
                    &crate::kernel::test_terms::int32_var(Variable(971_152)),
                )
                .unwrap();
            assert_ne!(result, condition);
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= 5 * p[0] + 100),
        "{samples:?}"
    );
}

#[test]
fn refused_boolean_transport_does_not_export_shared_guard_prefixes() {
    for size in [16, 64, 256] {
        let mut root = KernelTerm::variable(KernelType::Bool, Variable(969_000));
        for _ in 0..size {
            root = KernelTerm::intern(
                KernelType::Bool,
                KernelTermNode::BoolEqual {
                    arguments: [root.clone(), root],
                },
            );
        }
        let after = crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new());
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                assert!(
                    crate::kernel::memory_history::transport_framed_common_condition(
                        &root, &after, None
                    )
                    .is_none()
                );
            }
        });
        assert!(work <= size, "size={size}, work={work}");
    }
}

#[test]
fn boolean_transport_keeps_shared_arithmetic_operands() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut operand = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(972_010),
        );
        for _ in 0..size {
            operand = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [operand.clone(), operand],
            );
        }
        let zero = roots::machine_literal(format, 0);
        let guard =
            KernelTerm::boolean_comparison_raw(format, CompareRelation::LessThan, [operand, zero]);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let actual = crate::kernel::memory_history::transport_framed_common_condition(
                &guard,
                &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
                None,
            )
            .unwrap();
            assert_eq!(actual, guard);
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}

/// Words a value's `Hash` writes.
#[derive(Default)]
struct CountingHasher(usize);

impl std::hash::Hasher for CountingHasher {
    fn finish(&self) -> u64 {
        0
    }
    fn write(&mut self, bytes: &[u8]) {
        self.0 += bytes.len().div_ceil(8).max(1);
    }
}

#[test]
fn term_fingerprints_cost_one_node_at_any_depth() {
    // A term's fingerprint is computed when its key is built, from the node
    // and its children's stored fingerprints, and its hash writes that one
    // word. Neither walks the children, so both stay flat as a chain deepens.
    let mut costs = Vec::new();
    for depth in [8, 64, 512] {
        let mut interner = Interner::default();
        let mut top = interner.intern(NodeKey::new(
            KernelType::Integer,
            KernelTermNode::IntegerLiteral(2_000_000.into()),
        ));
        for _ in 0..depth {
            top = interner.intern(NodeKey::new(
                KernelType::Integer,
                KernelTermNode::IntegerOperation {
                    operator: KernelIntegerOperator::Negate,
                    arguments: vec![top],
                },
            ));
        }
        let parent = KernelTermNode::IntegerOperation {
            operator: KernelIntegerOperator::Negate,
            arguments: vec![top.clone()],
        };
        let mut key_words = CountingHasher::default();
        std::hash::Hash::hash(&parent, &mut key_words);
        let mut term_words = CountingHasher::default();
        std::hash::Hash::hash(&top, &mut term_words);
        assert_eq!(term_words.0, 1, "depth={depth}");
        costs.push(key_words.0);
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn a_shared_fold_input_and_shadowed_use_scale_with_scopes_and_edges() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::primitives::structure::BindingCarrier;
    let mut samples = Vec::new();
    for depth in [16usize, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let name = Variable(100);
        let x = KernelTerm::variable(KernelType::Integer, name);
        let y = KernelTerm::variable(KernelType::Integer, Variable(102));
        let mut term = x.clone();
        for _ in 0..depth {
            term = KernelFold::new(
                KernelFoldIndex::Integer,
                name,
                Variable(101),
                [x.clone(), x.clone(), x.clone(), term],
            )
            .unwrap()
            .into_term();
        }
        let (mut bound, mut free) = (0, 0);
        let (changed, work) = measure_deterministic_work(|| {
            term.transform(|node, scope| {
                if node == &x {
                    if let Some(position) = scope.position(name, BindingCarrier::Integer) {
                        assert_eq!(position + 2, scope.stack.len());
                        bound += 1;
                    } else {
                        free += 1;
                        return Ok(Some(y.clone()));
                    }
                }
                Ok(None)
            })
            .unwrap()
        });
        assert_eq!((free, bound), (1, depth));
        assert_eq!(&changed.children()[..3], &[y.clone(), y.clone(), y]);
        assert_eq!(changed.children()[3], term.children()[3]);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[0] > 0 && pair[1] <= 4 * pair[0] + 32, "{samples:?}");
    }
}

#[test]
fn an_intrinsic_walk_keeps_one_completed_summary_per_shared_node() {
    use crate::id_hash::U64Map;
    use crate::kernel::primitives::structure::{
        BindingStack, Operation, Step, Visits, WalkError, WalkResult,
    };
    use std::cell::Cell;

    struct Height<'a>(usize, &'a Cell<usize>);
    impl Clone for Height<'_> {
        fn clone(&self) -> Self {
            self.1.set(self.1.get() + 1);
            Self(self.0, self.1)
        }
    }
    struct Heights<'a> {
        copies: &'a Cell<usize>,
        completed: U64Map<Height<'a>>,
        entered: usize,
        stop: Option<u64>,
    }
    impl<'a> Operation for Heights<'a> {
        type Value = Height<'a>;
        fn visits(&self) -> Visits {
            Visits::Intrinsic
        }
        fn intrinsic_cache(&mut self) -> Option<&mut U64Map<Self::Value>> {
            Some(&mut self.completed)
        }
        fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<Self::Value>> {
            self.entered += 1;
            if matches!(term.node(), KernelTermNode::Variable(_)) {
                Ok(Step::Done(Height(0, self.copies)))
            } else {
                Ok(Step::Descend)
            }
        }
        fn finish(
            &mut self,
            term: &KernelTerm,
            _: &BindingStack,
            inputs: Vec<Self::Value>,
        ) -> WalkResult<Self::Value> {
            if self.stop == Some(term.id()) {
                return Err(WalkError::Work);
            }
            assert_eq!(inputs.len(), 2);
            assert_eq!(inputs[0].0, inputs[1].0);
            Ok(Height(inputs[0].0 + 1, self.copies))
        }
    }
    let _session = crate::kernel::VerificationSession::enter();
    for depth in [16usize, 64, 256] {
        let copies = Cell::new(0);
        let mut root = KernelTerm::variable(KernelType::Integer, Variable(192));
        for _ in 0..depth {
            root =
                KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![root.clone(), root])
                    .unwrap();
        }
        let mut reader = Heights {
            copies: &copies,
            completed: Default::default(),
            entered: 0,
            stop: Some(root.id()),
        };
        assert!(matches!(
            root.fold_scoped(&mut reader),
            Err(WalkError::Work)
        ));
        assert_eq!(reader.entered, depth + 1);
        assert!(!reader.completed.contains_key(&root.id()));
        assert_eq!(reader.completed.len(), depth);
        // One copy per completed producer and one per repeated child.
        // A redundant walk-local table would copy every producer again.
        assert_eq!(copies.get(), 2 * depth);
        reader.stop = None;
        assert_eq!(root.fold_scoped(&mut reader).unwrap().0, depth);
        assert_eq!(reader.entered, depth + 2);
        assert_eq!(reader.completed.len(), depth + 1);
        assert_eq!(copies.get(), 2 * depth + 3);
        assert_eq!(root.fold_scoped(&mut reader).unwrap().0, depth);
        assert_eq!(reader.entered, depth + 2);
        assert_eq!(copies.get(), 2 * depth + 4);
    }
}
