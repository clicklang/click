//! Pointer indices are raised in their existing address context. Keep their
//! numeric children shared; no independent offset syntax or fact-based narrowing.
use super::*;
use crate::kernel::{KernelTermNode as N, MachineOperandView as V, SharedMachineIntegerTerm};
use std::collections::HashSet;

/// A source index may already be native. Do not import a newly computed
/// native displacement merely to hand it straight to the native raiser.
pub(super) enum SourceIndex {
    Native(OldMachineTerm),
    Shared(SharedMachineIntegerTerm),
}
impl SourceIndex {
    pub(super) fn operand_view(&self) -> V<'_> {
        match self {
            Self::Native(term) => V::Old(term),
            Self::Shared(term) => term
                .written_root()
                .map_or_else(|| term.operand_view(), V::Shared),
        }
    }
    #[cfg(test)]
    pub(super) fn shared_operand(&self) -> Option<&crate::kernel::KernelTerm> {
        match self {
            Self::Native(_) => None,
            Self::Shared(term) => term.shared_operand(),
        }
    }
}

/// Structural inverse of the existing uint32 index widening. A signed-wide
/// index and every other cast retain their exact original carrier.
pub(super) fn source_index(
    value: &SharedMachineIntegerTerm,
    unsigned: bool,
) -> SharedMachineIntegerTerm {
    if unsigned
        && let Some((MachineCastSpelling::UInt64From32, MachineIntegerType::UInt32, _, index)) =
            value.operand_view().cast()
    {
        return index.retain(MachineIntegerType::UInt32);
    }
    value.clone()
}

/// Inspect a literal without asking opaque common calls for a native adapter.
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
        V::Old(value) => synthesize_surface_bitvector(value, parameters, state, names),
    }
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
                    OldMachineTerm::SharedLeaf(_)
                    | OldMachineTerm::RetainedLiteral(_)
                    | OldMachineTerm::Variable(_) => continue,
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
        let variable = OldMachineTerm::Variable(Variable(1014001));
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
