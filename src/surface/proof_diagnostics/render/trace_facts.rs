//! Typed diagnostic forms for facts without an exact source spelling.
use super::*;
#[cfg(test)]
use crate::kernel::OldMachineTerm;
#[cfg(test)]
use crate::kernel::binary_node;
#[cfg(test)]
use crate::kernel::{CompareRelation, MachineBinaryOp, MachineIntegerType};

impl Renderer<'_> {
    pub(super) fn resource_arguments(&mut self, arguments: &ResourceFieldValues) {
        self.push("(");
        for index in 0..arguments.len() {
            if !self.visit() {
                break;
            }
            if index > 0 {
                self.push(", ");
            }
            self.resource_field(arguments, index);
        }
        self.push(")");
    }

    pub(super) fn resource_field(&mut self, fields: &ResourceFieldValues, index: usize) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        if let Some(value) = fields.retained_program_slot(index) {
            self.stored_cvalue(value);
        } else {
            match fields.get(index).expect("displayed resource field") {
                ResourceFieldValue::Program(value) => self.cvalue(value),
                ResourceFieldValue::Integer(value) => self.native_integer(value),
                ResourceFieldValue::Algebraic(value) => self.algebraic(value),
            }
        }
        self.depth -= 1;
    }

    pub(super) fn resource_composition(&mut self, context: &crate::kernel::ResourceContext) {
        const LIMIT: usize = 8;
        let (count, entries) = context.diagnostic_facts(LIMIT);
        self.push("validated-composition { ");
        for (index, fact) in entries.enumerate() {
            if !self.visit() {
                break;
            }
            if index > 0 {
                self.push("; ");
            }
            match fact {
                ResourceFact::Own(resource, quantity) => {
                    self.push("owns ");
                    self.resource(resource);
                    self.push(" x ");
                    self.bitvector_operand(quantity.operand_view());
                }
                ResourceFact::View(resource) => {
                    self.push("views ");
                    self.resource(resource);
                }
            }
        }
        if count > LIMIT {
            self.fmt(format_args!(
                "; … {} more entries (context display limit)",
                count - LIMIT
            ));
        }
        self.push("; support details omitted }");
    }

    /// Spell the operator as well as its numeric interpretation. A shared
    /// term arena does not make signed/unsigned or 32/64-bit operations equal.
    pub(super) fn machine_operation(&mut self, value: MachineOperandView<'_>) -> bool {
        use crate::kernel::{MachineBinaryOp as Op, MachineIntegerType as M, MachineUnaryOp};
        if let Some((format, op, [left, right])) = value.binary() {
            let (kind, symbol) = match (format, op) {
                (M::Int32, Op::Add | Op::Subtract | Op::Multiply) => {
                    self.binary_bv(op.program_symbol(), left, right);
                    return true;
                }
                (M::Int32, Op::Divide) => ("bits32", "sdiv"),
                (M::UInt32, Op::Divide) => ("bits32", "udiv"),
                (M::Int32, Op::Remainder) => ("bits32", "srem"),
                (M::UInt32, Op::Remainder) => ("bits32", "urem"),
                (M::Int32, Op::ShiftRight) => ("bits32", "ashr"),
                (M::UInt32, Op::ShiftRight) => ("bits32", "lshr"),
                (M::Int32, Op::ShiftLeft | Op::BitwiseAnd | Op::BitwiseOr | Op::BitwiseXor) => {
                    ("bits32", op.program_symbol())
                }
                _ => (format.name(), op.program_symbol()),
            };
            self.push(kind);
            self.push("(");
            self.binary_bv(symbol, left, right);
            self.push(")");
            return true;
        }
        if let Some((format, MachineUnaryOp::BitwiseNot, inner)) = value.unary() {
            self.push(match format {
                M::Int32 => "BitwiseNot",
                M::UInt64 => "UInt64BitwiseNot",
                _ => "Int64BitwiseNot",
            });
            self.push("(");
            self.bitvector_operand(inner);
            self.push(")");
            return true;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{AlgebraicType, LoadKind, MemoryRange, ProgramValue, ResourceContext};

    fn render(fact: &Proposition) -> String {
        render_trace_fact_labeled(fact, &mut MemoryStateLabels::default())
    }

    #[test]
    fn inventory_fact_kinds_show_operands_instead_of_opaque_counts() {
        let p = Address::symbolic(Variable(986_700));
        let memory = SymbolicMemory::new();
        let word = OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
            Box::new(p.clone()),
            LoadKind::Bits64,
        );
        let field = Resource::Memory(MemoryRange::new_with_element_width(
            p.clone(),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(0)),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(1)),
            8,
        ));
        let composite = Resource::Composite {
            name: "rb_child_links".into(),
            arguments: Vec::from([AlgebraicValue::Program(crate::kernel::int32(7))]).into(),
        };
        let model = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("Tree".into()),
            node: AlgebraicTermNode::Variable(Variable(986_701)),
        };
        let context = ResourceContext::new().unchecked_with_fact(ResourceFact::Own(
            field.clone(),
            Box::new(crate::kernel::StoredMachineTerm::from(1)),
        ));
        let facts = [
            (
                Proposition::condition_is(
                    StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int64,
                        CompareRelation::Equal,
                        [
                            &OldMachineTerm::written_binary(
                                MachineIntegerType::UInt64,
                                MachineBinaryOp::BitwiseAnd,
                                word,
                                OldMachineTerm::uint64_constant(1),
                            ),
                            &OldMachineTerm::uint64_constant(0),
                        ]
                        .map(MachineOperandView::Old),
                    ),
                    true,
                ),
                "read<Bits64>",
            ),
            (
                Proposition::condition_is(
                    StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [
                            &OldMachineTerm::ClickFunctionApplication {
                                name: "rb_root_black".into(),
                                arguments: vec![PureFunctionArgument::algebraic(model.clone())],
                                declared: crate::kernel::DeclaredResultType::int32(),
                            },
                            &OldMachineTerm::constant(1),
                        ]
                        .map(MachineOperandView::Old),
                    ),
                    true,
                ),
                "rb_root_black(",
            ),
            (
                Proposition::condition_is(
                    StoredConditionTerm::written_address_equal(&p.clone(), &Address::null()),
                    false,
                ),
                "is false",
            ),
            (
                Proposition::Equal(
                    Term::Algebraic(model.clone().into()),
                    Term::Algebraic(model.into()),
                ),
                ":Tree",
            ),
            (
                Proposition::condition_is(
                    StoredConditionTerm::written_offset_equal(
                        &p.offset.clone(),
                        &AddressOffset::constant(16),
                    ),
                    true,
                ),
                "16",
            ),
            (
                Proposition::MemoryLoadable {
                    point: Default::default(),
                    memory,
                    base: p,
                    bytes: crate::kernel::StoredMachineTerm::from(8),
                    wide: false,
                },
                "bytes:uint32=8",
            ),
            (Proposition::ResourceComposition(context), "owns memory("),
            (
                Proposition::ResourceContains {
                    parent: Box::new(composite),
                    child: Box::new(field),
                },
                "rb_child_links(int32(7)) contains",
            ),
            (
                Proposition::VolatileAccess(std::sync::Arc::new(crate::kernel::VolatileAccess {
                    id: crate::kernel::VolatileEventId(123),
                    kind: crate::kernel::VolatileAccessKind::Write,
                    pointer: Address::symbolic(Variable(986_703)),
                    value_type: crate::kernel::ProgramType::UInt64,
                    value: ProgramValue::uint64_literal(1).into(),
                })),
                "volatile-write-event#123(",
            ),
        ];
        for (fact, expected) in facts {
            let text = render(&fact);
            assert!(text.contains(expected), "{text}");
            assert!(
                !text.contains("opaque")
                    && !text.contains("bounded operation")
                    && !text.contains("no exact"),
                "{text}"
            );
        }
    }

    #[test]
    fn trace_reads_preserve_state_and_load_kind_without_current_pointer_names() {
        let address = Address::symbolic(Variable(986_702));
        let first = crate::kernel::intern_memory(SymbolicMemory::new());
        let second =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block("trace_changed", 4));
        let load = |memory, kind| {
            Term::Bitvector32(crate::kernel::StoredMachineTerm::from_written_word(
                crate::kernel::MachineIntegerType::Int32,
                OldMachineTerm::read_named(memory, Box::new(address.clone()), kind),
            ))
        };
        let fact = Proposition::Equal(
            load(crate::kernel::ProgramPoint::at(&first), LoadKind::UInt8),
            load(crate::kernel::ProgramPoint::at(&second), LoadKind::Bits64),
        );
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(986_702), "mutable_local".into());
        let text = render_trace_fact_labeled(&fact, &mut labels);
        assert!(
            text.contains("read<UInt8>(state#1, pointer=value#1)"),
            "{text}"
        );
        assert!(
            text.contains("read<Bits64>(state#2, pointer=value#1)"),
            "{text}"
        );
        assert!(!text.contains("mutable_local"));
    }

    #[test]
    fn resource_composition_lists_bounded_entries_and_explicit_omissions() {
        for count in [8, 64, 512] {
            let context = ResourceContext::new().unchecked_with_facts((0..count).map(|id| {
                ResourceFact::View(Resource::Token {
                    name: format!("token_{id}"),
                    arguments: Vec::<AlgebraicValue>::new().into(),
                })
            }));
            let text = render(&Proposition::ResourceComposition(context));
            assert_eq!(text.matches("views token_").count(), 8, "{text}");
            assert_eq!(text.contains("more entries"), count > 8, "{text}");
            assert!(text.contains("support details omitted"));
            assert!(text.len() < 1024);
        }
    }

    #[test]
    fn owned_quantity_in_a_composition_keeps_its_written_cast() {
        use crate::kernel::{KernelTerm, KernelTermExport, MachineCastSpelling, StoredMachineTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::machine_cast_shared(
            MachineCastSpelling::UInt64FromInt32,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
            KernelTerm::int32_literal(17),
        );
        let quantity = StoredMachineTerm::from_value(root.clone().into()).unwrap();
        let context = ResourceContext::new().unchecked_with_facts([ResourceFact::Own(
            Resource::Token {
                name: "portion".into(),
                arguments: Vec::<AlgebraicValue>::new().into(),
            },
            Box::new(quantity),
        )]);
        let exports = KernelTermExport::machine_export_count();
        let text = render(&Proposition::ResourceComposition(context));
        assert!(text.contains("UInt64FromInt32(17)"), "{text}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_cast_trace_keeps_both_spellings_at_the_same_formats() {
        use crate::kernel::{KernelTerm, KernelTermExport, StoredMachineTerm};
        use MachineIntegerType as Ty;
        let _session = crate::kernel::VerificationSession::enter();
        let source = KernelTerm::int32_literal(u32::MAX);
        let word = |spelling| {
            let root =
                KernelTerm::machine_cast_shared(spelling, Ty::Int32, Ty::UInt64, source.clone());
            Term::Bitvector32(StoredMachineTerm::from_value(root.into()).unwrap())
        };
        let proposition = Proposition::Equal(
            word(MachineCastSpelling::Generic),
            word(MachineCastSpelling::UInt64FromInt32),
        );
        let exports = KernelTermExport::machine_export_count();
        let text = render(&proposition);
        assert!(text.contains("uint64(4294967295)"), "{text}");
        assert!(text.contains("UInt64FromInt32(4294967295)"), "{text}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_conditional_trace_visits_the_guard_and_both_written_arms() {
        use crate::kernel::{KernelTerm, KernelTermExport, StoredMachineTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let guard = KernelTerm::boolean_literal(false);
        let root = KernelTerm::machine_if_shared(
            format,
            [
                guard.clone(),
                KernelTerm::int32_literal(81),
                KernelTerm::int32_literal(37),
            ],
        );
        let fact = Proposition::Equal(
            Term::Bitvector32(StoredMachineTerm::from_value(root.into()).unwrap()),
            Term::Bitvector32(0.into()),
        );
        let exports = KernelTermExport::machine_export_count();
        let text = render(&fact);
        assert!(text.contains("if(false, 81, 37)"), "{text}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn machine_operations_keep_width_signedness_and_casts() {
        let a = OldMachineTerm::var(Variable(986_703));
        let b = OldMachineTerm::constant(2);
        for (value, expected) in [
            (
                OldMachineTerm::written_binary(
                    MachineIntegerType::Int64,
                    MachineBinaryOp::Divide,
                    a.clone(),
                    b.clone(),
                ),
                "int64(",
            ),
            (
                OldMachineTerm::written_binary(
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::Divide,
                    a.clone(),
                    b.clone(),
                ),
                "uint64(",
            ),
            (
                binary_node!(UInt32, ShiftRight, a.clone(), b.clone()),
                "lshr",
            ),
            (binary_node!(Int32, ShiftRight, a.clone(), b), "ashr"),
            (
                OldMachineTerm::legacy_cast(MachineCastSpelling::UInt64FromInt32, Box::new(a)),
                "UInt64FromInt32(",
            ),
        ] {
            let text = render(&Proposition::Equal(
                Term::Bitvector32(crate::kernel::StoredMachineTerm::from_written_word(
                    crate::kernel::MachineIntegerType::Int32,
                    value,
                )),
                Term::Bitvector32(crate::kernel::StoredMachineTerm::from(0)),
            ));
            assert!(text.contains(expected), "{text}");
        }
    }
}

#[cfg(test)]
mod extended_state_tests {
    use super::*;

    #[test]
    fn trace_labels_retain_late_state_identities_without_more_structural_comparisons() {
        let mut labels = MemoryStateLabels::default();
        let fact =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        render_trace_fact_labeled(&fact, &mut labels);
        let memories: Vec<_> = (0..64)
            .map(|i| SymbolicMemory::new().with_block(format!("late_{i}"), 8))
            .collect();
        for (i, memory) in memories.iter().enumerate() {
            assert_eq!(labels.memory_state_name(memory), format!("state#{}", i + 1));
        }
        for (i, memory) in memories.iter().enumerate().rev() {
            assert_eq!(
                labels.memory_state_name(&memory.clone()),
                format!("state#{}", i + 1)
            );
        }
        assert!(
            labels
                .trace_legend()
                .contains("separately constructed equal memories")
        );
    }
}
