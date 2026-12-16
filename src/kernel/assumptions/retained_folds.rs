//! Read dependencies of the explicitly selected common fold children.
//! SymbolicMemory state checks, opaque-call refusals and address handling stay in the
//! existing leaf readers; no registry or memory history is searched here.
use super::*;
use crate::kernel::{KernelFold, KernelTermNode, KernelType};

impl MemoryLoadCollector<'_> {
    pub(super) fn fold(&mut self, fold: &KernelFold, width: Option<u32>) -> Result<(), String> {
        let endpoint_width = match fold.index.ty() {
            KernelType::Program(ty) => Some(ty.byte_width()),
            _ => width,
        };
        let result_width = match fold.result_type() {
            KernelType::Program(ty) => Some(ty.byte_width()),
            _ => width,
        };
        let pending = vec![
            (&fold.arguments[3], result_width),
            (&fold.arguments[2], result_width),
            (&fold.arguments[1], endpoint_width),
            (&fold.arguments[0], endpoint_width),
        ];
        self.common(pending)
    }

    pub(super) fn common(
        &mut self,
        mut pending: Vec<(&KernelTerm, Option<u32>)>,
    ) -> Result<(), String> {
        let mut seen = BTreeSet::new();
        while let Some((term, width)) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return Err("memory-load collection exceeded its checking budget".into());
            }
            if !seen.insert((term.id(), width)) {
                continue;
            }
            // Keep nested machine folds in this query's worklist. Delegating each
            // arithmetic parent separately would revisit a fold shared by the
            // initial value and body, recursively doubling the same dependency work.
            if !term.has_machine_folds()
                && !term.has_machine_matches()
                && !matches!(
                    term.node(),
                    KernelTermNode::Fold(_) | KernelTermNode::Match(_)
                )
                && term.is_shared_machine_operand()
            {
                self.shared_machine_root(term, width)?;
                continue;
            }
            match term.node() {
                KernelTermNode::Match(matched) => {
                    for (arm, body) in matched.arms.iter().zip(&matched.arguments[1..]).rev() {
                        pending.push((body, width));
                        for binding in arm.bindings.iter().rev() {
                            let width = match binding.ty() {
                                KernelType::Program(ty) => Some(ty.byte_width()),
                                _ => None,
                            };
                            pending.push((binding, width));
                        }
                    }
                    pending.push((&matched.arguments[0], None));
                }
                KernelTermNode::Fold(fold) => {
                    let endpoint_width = match fold.index.ty() {
                        KernelType::Program(ty) => Some(ty.byte_width()),
                        _ => width,
                    };
                    let width = match fold.result_type() {
                        KernelType::Program(ty) => Some(ty.byte_width()),
                        _ => width,
                    };
                    pending.push((&fold.arguments[3], width));
                    pending.push((&fold.arguments[2], width));
                    pending.push((&fold.arguments[1], endpoint_width));
                    pending.push((&fold.arguments[0], endpoint_width));
                }
                KernelTermNode::ImportedScalar(input) => {
                    self.word_input(term, Some(input.carrier().byte_width()))?
                }
                KernelTermNode::FloatRead(_) => {
                    self.memory_read_descriptor(
                        term.float_read_parts().expect("floating read"),
                        width,
                    )?;
                }
                KernelTermNode::FloatCompare {
                    format, arguments, ..
                } => {
                    let width = Some(format.load_kind().byte_width());
                    pending.extend(arguments.iter().rev().map(|child| (child, width)));
                }
                KernelTermNode::FloatClassify {
                    format, operand, ..
                } => {
                    pending.push((operand, Some(format.load_kind().byte_width())));
                }
                KernelTermNode::FloatCall(_) => {
                    return Err("opaque Click function may hide a current memory load".into());
                }
                KernelTermNode::NativeDescriptor(_)
                | KernelTermNode::ObservedArgument(_)
                | KernelTermNode::CallArgument(_) => match term.written_argument().unwrap() {
                    PureFunctionArgument::Integer(value) => self.shared_integer(value, width)?,
                    PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(
                        value,
                    )) => self.shared_machine(value, width)?,
                    crate::kernel::program_argument!(ProgramValue::Bool(value)) => {
                        pending.push((value.operand_root(), Some(ProgramType::Bool.byte_width())));
                    }
                    crate::kernel::program_argument!(value) => self.program_value(value)?,
                    PureFunctionArgument::Algebraic(value) => self.algebraic(value)?,
                    PureFunctionArgument::ArrayRef { .. } => {
                        return Err("opaque fold operand may hide a current memory load".into());
                    }
                },
                KernelTermNode::ObservedPointer(value) => {
                    let Some(pointer) = value.source().pointer_payload() else {
                        return Err("opaque fold operand may hide a current memory load".into());
                    };
                    push_offset_memory_loads(
                        std::iter::once(pointer.node().address.offset()),
                        &mut pending,
                    )?;
                }
                KernelTermNode::MachineObservation { format, operand } => {
                    pending.push((operand, Some(format.format().byte_width())));
                }
                KernelTermNode::BoolCompare {
                    format, arguments, ..
                }
                | KernelTermNode::BoolOverflow {
                    format, arguments, ..
                } => {
                    pending.extend(
                        arguments
                            .iter()
                            .rev()
                            .map(|child| (child, Some(format.carrier_bytes()))),
                    );
                }
                KernelTermNode::AddressOffsetEqual { arguments } => {
                    push_offset_memory_loads(arguments.iter(), &mut pending)?;
                }
                KernelTermNode::PointerTermEqual { arguments } => {
                    pending.extend(arguments.iter().rev().map(|term| (term, None)));
                }
                _ if let Some(pointer) = term.pointer_payload() => {
                    if let Some(count) = pointer.len() {
                        pending.push((count, Some(MachineIntegerType::UInt64.carrier_bytes())));
                    }
                    push_offset_memory_loads(
                        pointer.addresses().map(|address| address.offset()),
                        &mut pending,
                    )?;
                }
                KernelTermNode::PointerEqual(pair) => {
                    for count in pair
                        .arguments()
                        .iter()
                        .rev()
                        .filter_map(|value| value.len())
                    {
                        pending.push((count, Some(MachineIntegerType::UInt64.carrier_bytes())));
                    }
                    push_offset_memory_loads(
                        pair.arguments()
                            .iter()
                            .flat_map(|value| value.addresses())
                            .map(|address| address.offset()),
                        &mut pending,
                    )?;
                }
                KernelTermNode::AddressEqual { arguments, .. } => {
                    push_offset_memory_loads(
                        arguments.iter().map(|address| address.offset()),
                        &mut pending,
                    )?;
                }
                KernelTermNode::IntegerCompare { arguments, .. }
                | KernelTermNode::BoolEqual { arguments } => {
                    pending.extend(arguments.iter().rev().map(|child| (child, None)));
                }
                KernelTermNode::If { arguments } if term.ty() == &KernelType::Bool => {
                    pending.extend(arguments.iter().rev().map(|child| (child, None)));
                }
                KernelTermNode::If { arguments } => {
                    pending.push((&arguments[2], width));
                    pending.push((&arguments[1], width));
                    pending.push((&arguments[0], None));
                }
                KernelTermNode::BoolCast { operand, .. } => pending.push((operand, None)),
                KernelTermNode::IntegerToMachine {
                    destination,
                    operand,
                } => {
                    pending.push((operand, Some(destination.format().byte_width())));
                }
                KernelTermNode::MachineBinary {
                    format, arguments, ..
                } => {
                    let width = if matches!(
                        format,
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32
                    ) {
                        width
                    } else {
                        Some(8)
                    };
                    pending.extend(arguments.iter().rev().map(|child| (child, width)));
                }
                KernelTermNode::MachineCast {
                    encoding: MachineCastSpelling::Generic,
                    source,
                    operand,
                    ..
                } => {
                    pending.push((operand, Some(source.format().byte_width())));
                }
                KernelTermNode::FloatConvert { .. } => {
                    return Err("opaque pure function may hide a current memory load".into());
                }
                KernelTermNode::ApplicationCount(_) | KernelTermNode::Call { .. } => {
                    return Err(if term.ty() == &KernelType::Integer {
                        "opaque integer function may hide a current memory load"
                    } else {
                        "opaque Click function may hide a current memory load"
                    }
                    .into());
                }
                _ => pending.extend(term.children().iter().rev().map(|child| (child, width))),
            }
        }
        Ok(())
    }

    pub(super) fn offset(
        &mut self,
        offset: &crate::kernel::SharedAddressOffset,
    ) -> Result<(), String> {
        let mut pending = Vec::new();
        push_offset_memory_loads(std::iter::once(offset), &mut pending)?;
        for (index, width) in pending.into_iter().rev() {
            self.shared_machine_root(index, width)?;
        }
        Ok(())
    }
}

fn push_offset_memory_loads<'a>(
    roots: impl IntoIterator<Item = &'a crate::kernel::SharedAddressOffset>,
    pending: &mut Vec<(&'a KernelTerm, Option<u32>)>,
) -> Result<(), String> {
    let mut offsets: Vec<_> = roots.into_iter().collect();
    offsets.reverse();
    let mut seen_offsets = std::collections::HashSet::new();
    let mut indices = Vec::new();
    while let Some(offset) = offsets.pop() {
        if !seen_offsets.insert(offset) {
            continue;
        }
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return Err("memory-load collection exceeded its checking budget".into());
        }
        match offset.node() {
            crate::kernel::KernelAddressOffset::Add(children) => {
                offsets.extend(children.iter().rev())
            }
            crate::kernel::KernelAddressOffset::Int32Scaled { value, .. } => {
                indices.push((value, Some(4)))
            }
            crate::kernel::KernelAddressOffset::Int64Scaled { value, .. } => {
                indices.push((value, Some(8)))
            }
            _ => {}
        }
    }
    pending.extend(indices.into_iter().rev());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::KernelTermImport;

    #[test]
    fn contract_offset_loads_use_retained_widths_and_states() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::at(&crate::kernel::intern_memory_ref(&memory));
        let word = Address::symbolic(Variable(999967));
        let wide = Address::symbolic(Variable(999968));
        use crate::kernel::test_terms::{read_root, scaled_int32_root, scaled_int64_root};
        let offset = AddressOffset::raw_add(
            scaled_int32_root(
                read_root(
                    MachineIntegerType::Int32,
                    point.clone(),
                    word.clone(),
                    LoadKind::Int32,
                ),
                4,
            ),
            scaled_int64_root(
                read_root(
                    MachineIntegerType::UInt64,
                    point,
                    wide.clone(),
                    LoadKind::Bits64,
                ),
                8,
                true,
            ),
        );
        let stored = crate::kernel::StoredPointerOffset::from(offset.clone());
        let mut native = Vec::new();
        MemoryLoadCollector::new(&memory, &mut native)
            .pointer_offset(&offset.clone())
            .unwrap();
        let term = Term::PointerOffset(stored);
        let actual = current_memory_loads_in_term(&term, &memory).unwrap();
        assert_eq!(actual, native);
        assert_eq!(actual, [(word, 4), (wide, 8)]);
        let later = memory.with_block("later offset memory", 4);
        assert!(
            current_memory_loads_in_term(&term, &later)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn common_float_conversions_preserve_native_memory_collection_refusal() {
        let _session = crate::kernel::VerificationSession::enter();
        for (source, target) in [
            (ProgramType::Float32, ProgramType::Int32),
            (ProgramType::Float64, ProgramType::UInt64),
            (ProgramType::Int32, ProgramType::Float32),
        ] {
            let operand = KernelTerm::variable(KernelType::Program(source), Variable(999973));
            let root = KernelTerm::numeric_float_convert(target, source, operand).unwrap();
            let current = SymbolicMemory::new();
            let mut loads = Vec::new();
            let error = MemoryLoadCollector::new(&current, &mut loads)
                .common(vec![(&root, None)])
                .unwrap_err();
            assert_eq!(error, "opaque pure function may hide a current memory load");
            assert!(loads.is_empty());
        }
    }

    #[test]
    fn retained_fold_guard_reads_keep_their_read_width() {
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::Int16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let current = SymbolicMemory::new();
            let pointer = Address::symbolic(Variable(991510));
            let source = IntegerTerm::RangeFold {
                index: IntegerRangeFoldIndex::Integer {
                    start: IntegerTerm::constant_i64(0).into(),
                    end: IntegerTerm::Variable(Variable(991511)).into(),
                },
                initial: IntegerTerm::constant_i64(0).into(),
                accumulator: Variable(991512),
                item: Variable(991513),
                body: IntegerTerm::If {
                    condition: crate::kernel::test_terms::root_condition::written_comparison(
                        format,
                        CompareRelation::LessThan,
                        [
                            &crate::kernel::test_terms::read_root(
                                format,
                                ProgramPoint::at(&crate::kernel::intern_memory_ref(&current)),
                                pointer.clone(),
                                LoadKind::Int32,
                            ),
                            &crate::kernel::test_terms::machine_literal(format, 0),
                        ],
                    ),
                    then_term: IntegerTerm::constant_i64(1).into(),
                    else_term: IntegerTerm::constant_i64(2).into(),
                }
                .into(),
            };
            let common =
                KernelFold::import_integer(&mut KernelTermImport::default(), &source).unwrap();
            let mut actual = Vec::new();
            MemoryLoadCollector::new(&current, &mut actual)
                .fold(&common, None)
                .unwrap();
            let mut expected = Vec::new();
            MemoryLoadCollector::new(&current, &mut expected)
                .integer_node(&source, None)
                .unwrap();
            assert_eq!(actual, expected);
            // The read is named at a point, so it reads its own kind's bytes
            // whatever comparison width surrounds it.
            assert_eq!(actual, vec![(pointer, LoadKind::Int32.byte_width())]);
        }
    }

    #[test]
    fn retained_fold_read_collection_preserves_states_widths_and_opaque_refusals() {
        let _session = crate::kernel::VerificationSession::enter();
        let current = SymbolicMemory::new();
        let memory = crate::kernel::intern_memory_ref(&current);
        let pointer = Address::symbolic(Variable(991501));
        let read = crate::kernel::test_terms::read_root(
            MachineIntegerType::UInt64,
            ProgramPoint::at(&memory),
            pointer.clone(),
            LoadKind::Bits64,
        );
        let bound = SharedIntegerRangeEndpoint::from_shared(read.clone()).unwrap();
        let source = IntegerTerm::RangeFold {
            index: IntegerRangeFoldIndex::UInt64 {
                start: bound.clone(),
                end: bound,
            },
            initial: IntegerTerm::constant_i64(0).into(),
            accumulator: Variable(991502),
            item: Variable(991503),
            body: IntegerTerm::Machine(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, read).unwrap(),
            )
            .into(),
        };
        for body_is_call in [false, true] {
            let mut source = source.clone();
            if body_is_call {
                let IntegerTerm::RangeFold { body, .. } = &mut source else {
                    unreachable!()
                };
                *body = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                    "opaque".into(),
                    vec![],
                ))
                .into();
            }
            let common =
                KernelFold::import_integer(&mut KernelTermImport::default(), &source).unwrap();
            let mut expected = Vec::new();
            let old = MemoryLoadCollector::new(&current, &mut expected).integer_node(&source, None);
            let mut actual = Vec::new();
            let new = MemoryLoadCollector::new(&current, &mut actual).fold(&common, None);
            assert_eq!(new, old);
            // Collection is a set of selected read dependencies; shared DAG
            // readings need not repeat an identical descriptor occurrence.
            actual.sort();
            actual.dedup();
            expected.sort();
            expected.dedup();
            assert_eq!(actual, expected);
            assert_eq!(actual, [(pointer.clone(), 8)]);
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/retained_folds.rs");
}

#[cfg(test)]
mod offset_condition_tests {
    use super::*;
    #[test]
    fn offset_condition_dependencies_preserve_widths() {
        use crate::kernel::{
            MachineIntegerType as Ty,
            test_terms::{read_root, scaled_int32_root, scaled_int64_root},
        };
        let _session = crate::kernel::VerificationSession::enter();
        let current = SymbolicMemory::new();
        let point = ProgramPoint::at(&crate::kernel::intern_memory_ref(&current));
        let left = Address::symbolic(Variable(998500));
        let right = Address::symbolic(Variable(998501));
        let source = StoredConditionTerm::written_offset_equal(
            &scaled_int32_root(
                read_root(Ty::Int32, point.clone(), left.clone(), LoadKind::Int32),
                4,
            ),
            &scaled_int64_root(
                read_root(Ty::Int64, point, right.clone(), LoadKind::Bits64),
                8,
                false,
            ),
        );
        let root = source.kernel_operand();
        let mut stored = Vec::new();
        let mut actual = Vec::new();
        MemoryLoadCollector::new(&current, &mut stored)
            .condition_operand(source.operand_view())
            .unwrap();
        MemoryLoadCollector::new(&current, &mut actual)
            .common(vec![(&root, None)])
            .unwrap();
        assert_eq!(stored, [(left, 4), (right, 8)]);
        assert_eq!(actual, stored);
    }
}

#[cfg(test)]
mod boolean_read_tests {
    use super::*;
    #[test]
    fn boolean_reads_keep_own_and_index_dependency_widths() {
        use crate::kernel::{
            KernelTermExport,
            test_terms::{int32_read, scaled_int32_root},
        };
        let _session = crate::kernel::VerificationSession::enter();
        let current = SymbolicMemory::new().with_block("bool-index", 4);
        let memory = crate::kernel::intern_memory(current.clone());
        let point = ProgramPoint::at(&memory);
        let index = SymbolicMemory::global_pointer("bool-index");
        let address = Address::new(
            AddressBase::Symbolic(Variable(999360)),
            scaled_int32_root(int32_read(point.clone(), index.clone()), 4),
        );
        let exports = KernelTermExport::machine_export_count();
        let source = StoredConditionTerm::boolean_cell_read(point, address.clone());
        let root = source.kernel_operand();
        let mut actual = Vec::new();
        MemoryLoadCollector::new(&current, &mut actual)
            .common(vec![(&root, None)])
            .unwrap();
        assert_eq!(actual, [(address, 1), (index, 4)]);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
