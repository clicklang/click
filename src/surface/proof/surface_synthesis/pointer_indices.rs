//! Pointer indices are raised in their existing address context. Keep their
//! numeric children shared; no independent offset syntax or fact-based narrowing.
use super::*;
use crate::kernel::{KernelTermNode as N, MachineOperandView as V, SharedMachineIntegerTerm};
use std::collections::HashSet;

/// A source index, retained as the shared index its offset carries.
pub(super) enum SourceIndex {
    Shared(SharedMachineIntegerTerm),
}
impl SourceIndex {
    pub(super) fn operand_view(&self) -> V<'_> {
        match self {
            Self::Shared(term) => term
                .written_root()
                .map_or_else(|| term.operand_view(), V::Shared),
        }
    }
    #[cfg(test)]
    pub(super) fn shared_operand(&self) -> Option<&crate::kernel::KernelTerm> {
        match self {
            Self::Shared(term) => term.shared_operand(),
        }
    }
}

/// Recover the source index from an unsigned wide offset. Its coordinate
/// is held as an int64, even when the source was a uint64 call.
pub(super) fn source_index(
    value: &SharedMachineIntegerTerm,
    unsigned: bool,
) -> SharedMachineIntegerTerm {
    if unsigned {
        let operand = value.operand_view();
        if let Some((MachineCastSpelling::UInt64From32, MachineIntegerType::UInt32, _, index)) =
            operand.cast()
        {
            return index.retain(MachineIntegerType::UInt32);
        }
        if matches!(operand, V::Shared(root) if matches!(root.node(), N::Call { .. })) {
            return operand.retain(MachineIntegerType::UInt64);
        }
    }
    value.clone()
}

/// Inspect a literal without asking opaque common calls for a native adapter.
/// The written bits of the literal [`literal`] reads, without building it.
pub(super) fn literal_bits(view: V<'_>) -> Option<(MachineIntegerType, u128)> {
    match view {
        V::Shared(root)
            if !matches!(
                root.node(),
                N::MachineLiteral(_) | N::MachineObservationInput { .. } | N::WrittenMachine(_)
            ) =>
        {
            None
        }
        view => view.written_literal_bits(),
    }
}

pub(super) fn literal(view: V<'_>) -> Option<OldMachineTerm> {
    match view {
        V::Shared(root)
            if !matches!(
                root.node(),
                N::MachineLiteral(_) | N::MachineObservationInput { .. } | N::WrittenMachine(_)
            ) =>
        {
            None
        }
        view => view.literal(),
    }
}

pub(super) fn raise(
    value: V<'_>,
    parameters: ParameterBinding<'_>,
    state: &ExecutionState,
    names: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match value {
        V::Shared(root) => raise_kernel_term(root, parameters, state, names),
        V::Old(value @ OldMachineTerm::ClickFunctionApplication { declared, .. }) => {
            let format = match declared.get()? {
                crate::kernel::KernelType::Program(ty) => {
                    MachineIntegerType::from_program_type(*ty)?
                }
                _ => return None,
            };
            raise_old_word(Some(format), value, parameters, state, names)
        }
        V::Old(value) => raise_old_word(None, value, parameters, state, names),
    }
}

/// Spell an unsigned wide index at the format of its retained read.
pub(super) fn raise_unsigned_wide_read(
    value: V<'_>,
    parameters: ParameterBinding<'_>,
    state: &ExecutionState,
    names: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (point, cell, kind) = value.written_read_point()?;
    if crate::kernel::LoadKind::of_type(ProgramType::UInt64) != Some(kind) {
        return None;
    }
    synthesize_typed_word_read(point, &cell, ProgramType::UInt64, parameters, state, names)
}

/// An indexed byte read can name the declared scalar call whose
/// literal arguments selected the byte. No other memory read is needed.
pub(super) fn byte_index_is_load_free(index: V<'_>) -> bool {
    let direct_call = matches!(index, V::Shared(root) if matches!(root.node(), N::Call { arguments, .. }
        if arguments.iter().all(|argument| literal(V::Shared(argument)).is_some())));
    direct_call || load_free(index)
}

/// Preserve the native local-index reader's policy, including opaque-call
/// refusals and the fact that it does not inspect conditional guards or load
/// registries. The shared memo belongs to this selected input only.
pub(super) fn load_free(root: V<'_>) -> bool {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    while let Some(view) = pending.pop() {
        if let V::Shared(root) = view {
            crate::instrumentation::record_deterministic_work(1);
            if !seen.insert(root.id()) {
                continue;
            }
        }
        if !consume_surface_synthesis_work("local-index") {
            return false;
        }
        if let V::Shared(root) = view
            && let Some(word) = root.retained_machine_input()
        {
            pending.push(V::Old(word));
        } else if let Some((_, arms)) = view.conditional_view() {
            pending.extend(arms);
        } else if let Some((_, _, _, operand)) = view.cast() {
            pending.push(operand);
        } else if let Some((_, _, operands)) = view.binary() {
            pending.extend(operands);
        } else if let Some((_, _, operand)) = view.unary() {
            pending.push(operand);
        } else if let Some((_, _, operands)) = view.fold() {
            pending.extend(operands);
        } else {
            let address = match view {
                V::Shared(root) => match root.node() {
                    N::MachineLiteral(_) | N::Variable(_) => continue,
                    N::IntegerAddress { address, .. } => {
                        let Ok(address) = address.written() else {
                            return false;
                        };
                        address
                    }
                    _ => return false,
                },
                V::Old(term) => match term {
                    word if V::from(word).written_leaf().is_some() => continue,
                    OldMachineTerm::IntegerAddress(pointer, _) => pointer,
                    OldMachineTerm::FloatArithmetic(operation) => {
                        pending.extend(operation.written_operands().map(V::Old));
                        continue;
                    }
                    OldMachineTerm::PureFunctionApplication { arguments, .. } => {
                        pending.extend(arguments.iter().map(V::Old));
                        continue;
                    }
                    _ => return false,
                },
            };
            pending.extend(
                address
                    .offset
                    .scaled_operands()
                    .into_iter()
                    .map(|index| index.operand_view()),
            );
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, VerificationSession};
    #[test]
    fn load_free_reader_keeps_existing_opaque_and_guard_policy() {
        let _session = VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let load = OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(&(crate::kernel::intern_memory(SymbolicMemory::new()))),
            Box::new(Address::symbolic(Variable(1014000))),
            crate::kernel::LoadKind::Int32,
        );
        let variable = OldMachineTerm::var(Variable(1014001));
        let cases = vec![
            (variable.clone(), true),
            (load.clone(), false),
            (
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        [V::Old(&load), V::Old(&OldMachineTerm::constant(0))],
                    ),
                    then_term: Box::new(variable.clone()),
                    else_term: Box::new(OldMachineTerm::constant(1)),
                },
                true,
            ),
            (
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(1014002)),
                    then_term: Box::new(variable.clone()),
                    else_term: Box::new(load.clone()),
                },
                false,
            ),
            (
                OldMachineTerm::RangeFold {
                    start: Box::new(OldMachineTerm::constant(0)),
                    end: Box::new(OldMachineTerm::constant(2)),
                    initial: Box::new(variable.clone()),
                    accumulator: Variable(1014003),
                    item: Variable(1014004),
                    body: Box::new(load),
                },
                false,
            ),
            (
                OldMachineTerm::PureFunctionApplication {
                    name: "opaque-machine".into(),
                    arguments: vec![variable.clone()],
                },
                true,
            ),
            (
                OldMachineTerm::ClickFunctionApplication {
                    name: "opaque-click".into(),
                    arguments: vec![],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
                false,
            ),
        ];
        for (native, expected) in cases {
            let shared =
                KernelTerm::retained_machine_operand(MachineIntegerType::Int32, V::Old(&native));
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(load_free(V::Old(&native)), expected, "{native:?}");
            assert_eq!(load_free(V::Shared(&shared)), expected, "{native:?}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
    #[test]
    fn numeric_address_indices_check_the_selected_operands_without_materializing_the_word() {
        use crate::kernel::{AddressObjectClass, LoadKind, ProgramPoint};

        let _session = VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let base = Address::symbolic(Variable(1014030));
        let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
        let format = MachineIntegerType::Int32;
        let read = KernelTerm::scalar_read_descriptor(format, &point, &base, LoadKind::Int32)
            .expect("typed int32 cell");
        for (index, expected) in [(KernelTerm::int32_literal(3), true), (read, false)] {
            let index = SharedMachineIntegerTerm::from_shared(format, index).unwrap();
            let address = base.with_offset(AddressOffset::raw_add(
                AddressOffset::constant(2),
                AddressOffset::int32_scaled(index.clone(), 4),
            ));
            let word = KernelTerm::shared_pointer_address_observation(
                MachineIntegerType::UInt64,
                address.shared().clone(),
                AddressObjectClass::NONE,
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(load_free(V::Shared(&word)), expected);
            assert!(!word.has_cached_machine_leaf());
            assert!(!index.has_boxed_operand());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn wide_source_index_only_removes_the_existing_unsigned32_widening() {
        let _session = VerificationSession::enter();
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(1014010));
        for spelling in [
            MachineCastSpelling::UInt64From32,
            MachineCastSpelling::Generic,
        ] {
            let root = KernelTerm::machine_cast_shared(
                spelling,
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
                variable.clone(),
            );
            let value =
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, root).unwrap();
            for unsigned in [false, true] {
                let exports = KernelTermExport::machine_export_count();
                let index = source_index(&value, unsigned);
                if unsigned && spelling == MachineCastSpelling::UInt64From32 {
                    assert_eq!(index.shared_operand(), Some(&variable));
                    assert_eq!(index.ty(), MachineIntegerType::UInt32);
                } else {
                    assert_eq!(index, value);
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}
#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/surface_synthesis/pointer_indices.rs");
}
