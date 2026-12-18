use super::*;

#[test]
fn float_atom_views_do_constant_work_beside_growing_arenas() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let unrelated = (0..size)
            .map(|index| KernelTerm::variable(KernelType::Integer, Variable(999900 + index)))
            .collect::<Vec<_>>();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let bits = match format {
                KernelFloatType::Float32 => 0x7fc00001,
                KernelFloatType::Float64 => 0x7ff8000000000001,
            };
            let exports = KernelTermExport::machine_export_count();
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                let root = format.literal_from_bits(bits);
                let view = FloatOperandView::from_shared(&root).unwrap();
                assert_eq!(view.format(), format);
                assert!(view.literal().is_some());
                assert_eq!(view.variable(), None);
                assert_eq!(view.literal_bits(), Some(bits));
                assert!(!root.has_cached_machine_leaf());
                root
            });
            assert!(work <= 4, "size={size}, work={work}");
            assert!(root.children().is_empty());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(unrelated.len(), size as usize);
        }
    }
}

#[test]
fn float_read_construction_keeps_growing_shared_addresses_and_states() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut index =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999920));
        let mut memory = SymbolicMemory::new();
        for i in 0..size {
            index = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [index.clone(), index],
            );
            memory = memory.with_block(format!("float-unrelated-{i}"), 8);
        }
        let memory = intern_memory(memory);
        let address = SharedAddress::new(
            SharedAddressBase::new(AddressBase::Symbolic(Variable(999921))),
            KernelAddressOffset::Int32Scaled {
                value: index,
                byte_width: 4,
            }
            .into_shared()
            .unwrap(),
        );
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let root = KernelTerm::float_read(
                    format,
                    crate::kernel::ProgramPoint::at(&memory),
                    address.clone(),
                );
                let KernelTermNode::FloatRead(read) = root.node() else {
                    panic!("read")
                };
                assert_eq!(read.parts().0.seen_memory().arena_id(), memory.arena_id());
                assert_eq!(read.parts().1, &address);
                assert_eq!(
                    root,
                    KernelTerm::float_read(
                        format,
                        crate::kernel::ProgramPoint::at(&memory),
                        address.clone()
                    )
                );
            });
            assert!(work <= 16, "size={size}, work={work}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn float_arithmetic_retains_dag_operands_without_exporting_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let mut root =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999931));
            for _ in 0..size {
                let child = root.clone();
                let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
                    KernelTerm::float_binary(
                        format,
                        FloatBinaryOperator::Add,
                        [root.clone(), root.clone()],
                    )
                    .unwrap()
                });
                assert!(work <= 4, "size={size}, work={work}");
                assert_eq!(next.children(), &[child.clone(), child]);
                assert!(next.0.machine_leaf.0.get().is_none());
                root = next;
            }
        }
    }
}

#[test]
fn float_arithmetic_machine_boundaries_reuse_the_typed_operands() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let mut input =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999932));
            for _ in 0..size {
                input = KernelTerm::float_negate(format, input).unwrap();
            }
            let exports = KernelTermExport::float_export_count();
            let argument = PureFunctionArgument::from(format.retain(input.clone()));
            let (root, import_work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTermImport::default().argument(&argument)
            });
            let (exported, export_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    KernelTermExport::float(&root).unwrap()
                });
            let retained = FloatOperandView::from_value(&exported).unwrap();
            assert_eq!(retained.retained_operand().id(), root.id());
            assert!(retained.syntax_equal(FloatOperandView::Shared(&input)));
            assert_eq!(root.id(), input.id());
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(import_work <= 4, "size={size}, work={import_work}");
            assert!(export_work <= 4, "size={size}, work={export_work}");
            assert!(root.0.machine_leaf.0.get().is_none());
        }
    }
}

#[test]
fn evaluated_float_arithmetic_reuses_symbolic_prefixes() {
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999958));
        for _ in 0..256 {
            let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
                let operand = FloatOperandView::Shared(&root);
                let sum = operand
                    .evaluated_binary(FloatBinaryOperator::Subtract, operand)
                    .unwrap();
                FloatOperandView::Shared(&sum).evaluated_negate()
            });
            assert!(work <= 20, "{format:?}: {work}");
            assert!(next.written_argument().is_none());
            root = next;
        }
    }
}

#[test]
fn conversion_rebuild_does_not_scan_symbolic_operand_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999951));
        for _ in 0..size {
            operand = KernelTerm::float_negate(KernelFloatType::Float32, operand).unwrap();
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTerm::numeric_conversion_folded(
                ProgramType::Float32,
                ProgramType::Float64,
                operand.clone(),
            )
            .unwrap()
        });
        assert_eq!(result.children(), std::slice::from_ref(&operand));
        assert!(!operand.has_cached_machine_leaf());
        assert!(work <= 1, "size={size}: work={work}");
    }
}

#[test]
fn float_conversion_chains_preserve_shared_operands_without_exports() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999962));
        let mut source = ProgramType::Float32;
        let exports = KernelTermExport::machine_export_count();
        for _ in 0..size {
            let target = if source == ProgramType::Float32 {
                KernelFloatType::Float64
            } else {
                KernelFloatType::Float32
            };
            let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::float_convert(target, source, root.clone()).unwrap()
            });
            assert!(work <= 4, "size={size}: work={work}");
            assert_eq!(next.children()[0].id(), root.id());
            root = next;
            source = target.program_type();
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let (native, export_work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTermExport::float(&root).unwrap()
        });
        assert!(export_work <= 3 * size + 4, "{size}: {export_work}");
        let (again, import_work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTermImport::default().argument(&PureFunctionArgument::from(native))
        });
        assert_eq!(again, root);
        assert!(import_work <= 5 * size + 8, "{size}: {import_work}");
    }
}

#[test]
fn float_to_machine_construction_retains_shared_float_prefixes() {
    let mut wide_costs = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999972));
        for _ in 0..size {
            operand = KernelTerm::float_binary(
                KernelFloatType::Float32,
                FloatBinaryOperator::Add,
                [operand.clone(), operand],
            )
            .unwrap();
        }
        let exports = KernelTermExport::machine_export_count();
        let float_exports = KernelTermExport::float_export_count();
        for target in [ProgramType::Int8, ProgramType::UInt32, ProgramType::Int64] {
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::numeric_float_convert(target, ProgramType::Float32, operand.clone())
                    .unwrap()
            });
            assert!(work <= 4, "size={size}, work={work}");
            assert_eq!(root.children()[0].id(), operand.id());
            if target == ProgramType::Int64 {
                let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
                    crate::kernel::RetainedInt64::from_operator_result(root.clone()).unwrap()
                });
                assert_eq!(value.operand_root(), &root);
                wide_costs.push(work);
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), float_exports);
    }
    assert!(
        wide_costs.iter().all(|&work| work == wide_costs[0]),
        "{wide_costs:?}"
    );
}

#[test]
fn float_to_machine_observations_and_exact_matching_do_not_export_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999975));
        for _ in 0..size {
            operand = KernelTerm::float_binary(
                KernelFloatType::Float32,
                FloatBinaryOperator::Add,
                [operand.clone(), operand],
            )
            .unwrap();
        }
        let root =
            KernelTerm::numeric_float_convert(ProgramType::Int32, ProgramType::Float32, operand)
                .unwrap();
        let other = root.with_machine_observation_type(MachineIntegerType::UInt32);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let shared = crate::kernel::SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int32,
                root.clone(),
            )
            .unwrap();
            assert_eq!(shared.operand_view().root_width(), None);
            assert!(crate::kernel::shared_machine_syntax_equal(&root, &other));
        });
        assert!(work <= 8, "size={size}, work={work}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn float_predicate_readers_keep_growing_shared_prefixes() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let mut value =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999978));
        for _ in 0..size {
            value =
                KernelTerm::float_binary(format, FloatBinaryOperator::Add, [value.clone(), value])
                    .unwrap();
        }
        let before = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let comparison = KernelTerm::float_compare(
                format,
                ComparisonOperator::Equal,
                [value.clone(), value.clone()],
            )
            .unwrap();
            let classification =
                KernelTerm::float_classify(format, FloatClassification::Nan, value.clone())
                    .unwrap();
            let (_, _, [a, b]) = BooleanOperandView::Shared(&comparison)
                .float_comparison()
                .unwrap();
            assert!(a.syntax_equal(b));
            let (_, _, operand) = BooleanOperandView::Shared(&classification)
                .float_classification()
                .unwrap();
            assert!(operand.syntax_equal(FloatOperandView::Shared(&value)));
            assert_eq!(classification.children()[0].id(), value.id());
        });
        assert!(work <= 8, "size={size}, work={work}");
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }
}

#[test]
fn float_call_construction_retains_growing_duplicate_arguments() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let exports = KernelTermExport::float_export_count();
            let mut root = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1008201),
            );
            for _ in 0..size {
                let child = root.clone();
                let (next, work) = crate::instrumentation::measure_deterministic_work(|| {
                    KernelTerm::float_call(
                        format,
                        "float_step".into(),
                        vec![(root.clone(), None), (root.clone(), None)],
                    )
                });
                assert!(work <= 4, "size={size}, work={work}");
                assert_eq!(next.children(), &[child.clone(), child]);
                root = next;
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
        }
    }
}

#[test]
fn float_call_import_and_export_reuse_each_typed_argument() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float64;
        let ty = KernelType::Program(format.program_type());
        let mut child = KernelTerm::variable(ty.clone(), Variable(1008202));
        for _ in 1..size {
            child = KernelTerm::float_call(format, "step".into(), vec![(child, None)]);
        }
        let call = KernelTerm::float_call(format, "step".into(), vec![(child.clone(), None)]);
        let exports = KernelTermExport::float_export_count();
        let argument = PureFunctionArgument::from(format.retain(call.clone()));
        let (root, import_work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTermImport::default().argument(&argument)
        });
        let (output, export_work) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTermExport::float(&root).unwrap()
        });
        let retained = FloatOperandView::from_value(&output).unwrap();
        assert_eq!(retained.retained_operand().id(), root.id());
        assert_eq!(root.children()[0].id(), child.id());
        assert!(retained.syntax_equal(FloatOperandView::Shared(&call)));
        assert_eq!(root.id(), call.id());
        let mut term = &root;
        for _ in 0..size {
            let (name, [argument]) = FloatOperandView::Shared(term).call().unwrap() else {
                panic!("one selected call argument");
            };
            assert_eq!(name, "step");
            term = argument;
        }
        assert_eq!(
            FloatOperandView::Shared(term).variable(),
            Some(Variable(1008202))
        );
        assert_eq!(KernelTermExport::float_export_count(), exports);
        assert!(
            import_work <= 8 * size + 8,
            "size={size}, work={import_work}"
        );
        assert!(
            export_work <= 8 * size + 8,
            "size={size}, work={export_work}"
        );
    }
}

#[test]
fn closed_float_predicate_checks_each_shared_arithmetic_node_once() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float64;
        let zero = format.literal_from_bits(0);
        let mut operand = zero.clone();
        for _ in 0..size {
            operand = KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [operand.clone(), operand],
            )
            .unwrap();
        }
        let predicate =
            KernelTerm::float_compare(format, ComparisonOperator::Equal, [operand, zero]).unwrap();
        let exports = KernelTermExport::float_export_count();
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            BooleanOperandView::Shared(&predicate).closed_float_predicate_value()
        });
        assert_eq!(value, Some(true));
        assert!(work <= 4 * size + 16, "size={size}, work={work}");
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }
}

#[test]
fn float_selections_skip_unselected_shared_arithmetic() {
    for size in [8, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float64;
        let negative_zero = format.literal_from_bits(1 << 63);
        let mut other = format.literal_from_bits(0x7ff8_0000_0000_0123);
        for _ in 0..size {
            other =
                KernelTerm::float_binary(format, FloatBinaryOperator::Add, [other.clone(), other])
                    .unwrap();
        }
        let selected = KernelTerm::written_conditional([
            KernelTerm::boolean_literal(true),
            negative_zero,
            other,
        ])
        .expect("type-preserving conditional");
        let exports = KernelTermExport::float_export_count();
        let (bits, work) = crate::instrumentation::measure_deterministic_work(|| {
            FloatOperandView::Shared(&selected).constant_bits()
        });
        assert_eq!(bits, Some(1 << 63));
        assert!(work <= 4, "size={size}, work={work}");
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }
}
