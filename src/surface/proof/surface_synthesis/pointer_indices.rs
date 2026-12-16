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
            Self::Shared(term) => V::Shared(term.producer()),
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
        if arguments.iter().all(|argument| literal_bits(V::Shared(argument)).is_some())));
    direct_call || load_free(index)
}

/// Preserve the native local-index reader's policy, including opaque-call
/// refusals and the fact that it does not inspect conditional guards or load
/// registries. The shared memo belongs to this selected input only.
pub(super) fn load_free(root: V<'_>) -> bool {
    // A machine call under a written argument was itself a written call.
    // Its standalone typed spelling follows the opaque-call policy instead.
    let mut pending = vec![(root, false)];
    let mut seen = HashSet::new();
    while let Some((view, written_argument)) = pending.pop() {
        if let V::Shared(root) = view {
            crate::instrumentation::record_deterministic_work(1);
            if !seen.insert((root.id(), written_argument)) {
                continue;
            }
        }
        if !consume_surface_synthesis_work("local-index") {
            return false;
        }
        if let Some(operands) = view
            .float_operation()
            .and_then(|float| float.arithmetic_operands())
        {
            pending.extend(operands.iter().map(|child| (V::Shared(child), true)));
            continue;
        }
        let retained = matches!(view, V::Shared(root) if matches!(root.node(),
            N::MachineObservationInput { .. } | N::WrittenMachine(_)));
        let view = if retained {
            view.written_producer()
        } else {
            view
        };
        if (written_argument || retained)
            && let V::Shared(root) = view
        {
            match root.node() {
                N::FloatLiteral { .. } => continue,
                N::FloatConvert { operand, .. } => {
                    pending.push((V::Shared(operand), true));
                    continue;
                }
                _ => {}
            }
        }
        if (written_argument
            || retained
            || matches!(view, V::Old(_))
            || matches!(view, V::Shared(root) if root.node().written_word_slots().is_some()))
            && let Some((_, arguments)) = view.word_call()
        {
            if !push_index_arguments(arguments, &mut pending) {
                return false;
            }
            continue;
        }
        let child = |operand| (operand, written_argument);
        if retained && view.written_leaf().is_some() {
            continue;
        }
        if let Some((_, arms)) = view.conditional_view() {
            pending.extend(arms.map(child));
        } else if let Some((_, _, _, operand)) = view.cast() {
            pending.push(child(operand));
        } else if let Some((_, _, operands)) = view.binary() {
            pending.extend(operands.map(child));
        } else if let Some((_, _, operand)) = view.unary() {
            pending.push(child(operand));
        } else if let Some((_, _, operands)) = view.fold() {
            pending.extend(operands.map(child));
        } else {
            let address = match view {
                V::Shared(root) => match root.node() {
                    N::MachineLiteral(_) | N::Variable(_) => continue,
                    N::ThreadHandle(_) if written_argument => continue,
                    node if let Some(address) = node
                        .written_word_slot()
                        .and_then(|slot| slot.written_address()) =>
                    {
                        address
                    }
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
                    _ => return false,
                },
            };
            pending.extend(
                address
                    .offset
                    .scaled_operands()
                    .into_iter()
                    .map(|index| (index.operand_view(), false)),
            );
        }
    }
    true
}

/// Inspect the selected operands of nested word calls. An unsized
/// argument can carry a read or an address without a typed expression.
fn push_index_arguments<'a>(
    arguments: crate::kernel::MachineCallWords<'a>,
    pending: &mut Vec<(V<'a>, bool)>,
) -> bool {
    use crate::kernel::MachineCallWords;
    let mut calls = vec![arguments];
    while let Some(words) = calls.pop() {
        let MachineCallWords::Written(slots) = words else {
            pending.extend(words.iter().map(|arg| (arg, true)));
            continue;
        };
        for (index, slot) in slots.iter().enumerate() {
            if let Some(root) = slot.syntax_root() {
                pending.push((V::Shared(root), true));
                continue;
            }
            if !consume_surface_synthesis_work("local-index") {
                return false;
            }
            if let Some((_, arguments)) = words.retained_untyped_call(index) {
                calls.push(arguments);
            } else if let Some(address) = slot.written_address() {
                pending.extend(
                    address
                        .offset
                        .scaled_operands()
                        .into_iter()
                        .map(|index| (index.operand_view(), false)),
                );
            } else {
                return false;
            }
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
        use crate::kernel::{StoredConditionTerm, test_terms as t};
        let load = t::int32_read(
            crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new())),
            Address::symbolic(Variable(1014000)),
        );
        let variable = t::int32_variable(1014001);
        let guard = t::root_condition::written_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [&load, &t::int32_literal(0)],
        );
        let call =
            |value| t::written_word_call(MachineIntegerType::Int32, "opaque-machine", [value]);
        let nested = t::word_call(MachineIntegerType::Int32, "nested", vec![variable.clone()]);
        let cases = [
            (nested.clone(), false),
            (call(nested), true),
            (variable.clone(), true),
            (load.clone(), false),
            (
                t::int32_if(&guard, variable.clone(), t::int32_literal(1)),
                true,
            ),
            (
                t::int32_if(
                    &StoredConditionTerm::variable(Variable(1014002)),
                    variable.clone(),
                    load.clone(),
                ),
                false,
            ),
            (
                t::int32_fold_node(
                    t::int32_literal(0),
                    t::int32_literal(2),
                    variable.clone(),
                    Variable(1014003),
                    Variable(1014004),
                    load.clone(),
                ),
                false,
            ),
            (call(variable), true),
            (call(load), false),
            (
                t::click_call(
                    "opaque-click",
                    vec![],
                    crate::kernel::DeclaredResultType::int32(),
                ),
                false,
            ),
        ];
        for (root, expected) in cases {
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(load_free(V::Shared(&root)), expected, "{root:?}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.node().written_call_has_native_output());
        }
    }

    #[test]
    fn local_index_follows_selected_calls_and_casts_without_producing_words() {
        use crate::kernel::test_terms as t;
        let _session = VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let ty = MachineIntegerType::Int32;
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let read = t::int32_read(point, Address::symbolic(Variable(1014022)));
        for (source, expected) in [(t::int32_variable(1014023), true), (read, false)] {
            let nested = t::nested_word_call(ty, "outer", "inner", [source]);
            let slot = t::selected_word_call(ty, &nested);
            let observed = KernelTerm::machine_observation_leaf(ty, slot);
            let cast = KernelTerm::fixture_written_cast(
                ty,
                MachineIntegerType::Int64,
                t::int32_variable(1014024),
            );
            let exports = KernelTermExport::machine_export_count();
            for root in [&nested, &observed] {
                assert_eq!(load_free(V::Shared(root)), expected);
                assert!(!root.node().written_call_has_native_output());
            }
            assert!(load_free(V::Shared(&cast)));
            assert!(!cast.written_compound_has_native_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn local_index_checks_float_arithmetic_children_without_opening_an_output() {
        use crate::kernel::{FloatBinaryOperator, KernelFloatType, ProgramPoint, intern_memory};
        let _session = VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
        let address = Address::symbolic(Variable(1014040));
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let read = KernelTerm::float_read(format, point.clone(), address.shared().clone());
            let input = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1014041),
            );
            let converted = KernelTerm::numeric_float_convert(
                format.program_type(),
                ProgramType::Int32,
                KernelTerm::int32_literal(5),
            )
            .unwrap();
            for (source, expected) in [(input, true), (read, false)] {
                let operand = KernelTerm::float_negate(format, source.clone()).unwrap();
                let root = KernelTerm::float_binary(
                    format,
                    FloatBinaryOperator::Add,
                    [converted.clone(), operand.clone()],
                )
                .unwrap();
                let outputs = KernelTermExport::float_export_count();
                assert_eq!(load_free(V::Shared(&root)), expected);
                for term in [&source, &converted, &operand, &root] {
                    assert!(!term.has_exported_machine_leaf());
                }
                assert_eq!(KernelTermExport::float_export_count(), outputs);
            }
        }
    }

    #[test]
    fn byte_indices_allow_declared_calls_only_with_literal_arguments() {
        use crate::kernel::test_terms as t;
        let _session = VerificationSession::enter();
        let _scope = SurfaceSynthesisScope::enter();
        let ty = KernelType::Program(ProgramType::Int32);
        for (last, expected) in [
            (t::int32_literal(0), true),
            (t::int32_variable(1014012), false),
        ] {
            let call = KernelTerm::fixture_call(
                ty.clone(),
                "byte_index".into(),
                vec![t::int32_literal(1), last],
            );
            let exports = KernelTermExport::machine_export_count();
            assert!(!load_free(V::Shared(&call)));
            assert_eq!(byte_index_is_load_free(V::Shared(&call)), expected);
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
