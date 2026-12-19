//! Shallow offset keys retain shared graphs. These are identities/selectors,
//! not evidence; state erasure still requires the existing checked bridge.
use super::*;
use crate::kernel::{
    KernelAddressOffset as O, MachineOperandView as V, SharedAddress, SharedAddressOffset,
    SharedPointer,
};

/// The memo belongs to this one lexical scope, never to an ambient fact set.
fn offsets<K: Clone>(
    root: &SharedAddressOffset,
    mut build: impl FnMut(&O, Option<[K; 2]>) -> Option<K>,
) -> Option<K> {
    let mut memo: HashMap<SharedAddressOffset, K> = HashMap::new();
    let mut pending = vec![(root.clone(), false)];
    while let Some((offset, finish)) = pending.pop() {
        if memo.contains_key(&offset) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        if let O::Add(children) = offset.node()
            && !finish
        {
            pending.push((offset.clone(), true));
            pending.extend(children.iter().rev().cloned().map(|child| (child, false)));
            continue;
        }
        let children = if let O::Add([a, b]) = offset.node() {
            Some([memo[a].clone(), memo[b].clone()])
        } else {
            None
        };
        let key = build(offset.node(), children)?;
        memo.insert(offset, key);
    }
    memo.remove(root)
}

pub(super) fn state_offset(root: &SharedAddressOffset) -> MemoryErasedAddressOffsetKey {
    offsets(root, |node, children| {
        Some(Canonical::new(match node {
            O::Constant(value) => {
                MemoryErasedAddressOffsetNode::Exact(AddressOffset::constant(*value))
            }
            O::Variable(value) => {
                MemoryErasedAddressOffsetNode::Exact(AddressOffset::variable(*value))
            }
            O::Add(_) => {
                let [a, b] = children.unwrap();
                MemoryErasedAddressOffsetNode::Add(a, b)
            }
            O::Int32Scaled { value, byte_width } => MemoryErasedAddressOffsetNode::Int32Scaled {
                value: memory_operands::operand(V::Shared(value)),
                byte_width: *byte_width,
            },
            O::Int64Scaled {
                value,
                byte_width,
                unsigned,
            } => MemoryErasedAddressOffsetNode::Int64Scaled {
                value: memory_operands::operand(V::Shared(value)),
                byte_width: *byte_width,
                unsigned: *unsigned,
            },
        }))
    })
    .expect("state key is total")
}

pub(super) fn alpha_offset<const ALLOW_LOADS: bool>(
    root: &SharedAddressOffset,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<AlphaAddressOffsetKey> {
    enum Frame {
        Visit(SharedAddressOffset),
        Add(SharedAddressOffset, usize),
    }
    // Registry definitions can contain local binders. Like the native load
    // memo, retain both the entry ordinal and the resulting ordinal.
    let mut memo: HashMap<(SharedAddressOffset, usize), (AlphaAddressOffsetKey, usize)> =
        HashMap::new();
    let mut numeric: HashMap<(u64, usize), Canonical<AlphaMachineKey>> = HashMap::new();
    let mut pending = vec![Frame::Visit(root.clone())];
    let mut values = Vec::new();
    while let Some(frame) = pending.pop() {
        match frame {
            Frame::Add(offset, before) => {
                let b = values.pop()?;
                let a = values.pop()?;
                let key = Canonical::new(AlphaPointerOffsetNode::Add(a, b));
                memo.insert((offset, before), (key.clone(), *next));
                values.push(key);
            }
            Frame::Visit(offset) => {
                alpha_work_checkpoint(bindings, 1)?;
                let before = *next;
                if let Some((key, after)) = memo.get(&(offset.clone(), before)) {
                    *next = *after;
                    values.push(key.clone());
                    continue;
                }
                let node = match offset.node() {
                    O::Add([a, b]) => {
                        pending.push(Frame::Add(offset.clone(), before));
                        pending.push(Frame::Visit(b.clone()));
                        pending.push(Frame::Visit(a.clone()));
                        continue;
                    }
                    O::Constant(value) => AlphaPointerOffsetNode::Constant(*value),
                    O::Variable(variable) => {
                        let key = alpha_pointer_offset_key_with_bindings::<ALLOW_LOADS>(
                            &AddressOffset::variable(*variable),
                            bindings,
                            next,
                        )?;
                        memo.insert((offset, before), (key.clone(), *next));
                        values.push(key);
                        continue;
                    }
                    O::Int32Scaled { value, byte_width }
                    | O::Int64Scaled {
                        value, byte_width, ..
                    } => {
                        let cache = (value.id(), *next);
                        let key = match numeric.get(&cache) {
                            Some(key) => key.clone(),
                            None => {
                                let key = Canonical::new(alpha_machine_key::<ALLOW_LOADS>(
                                    V::Shared(value),
                                    bindings,
                                    next,
                                )?);
                                numeric.insert(cache, key.clone());
                                key
                            }
                        };
                        match offset.node() {
                            O::Int64Scaled { unsigned, .. } => {
                                AlphaPointerOffsetNode::Int64Scaled {
                                    value: key,
                                    byte_width: *byte_width,
                                    unsigned: *unsigned,
                                }
                            }
                            _ => AlphaPointerOffsetNode::Int32Scaled {
                                value: key,
                                byte_width: *byte_width,
                            },
                        }
                    }
                };
                let key = Canonical::new(node);
                memo.insert((offset, before), (key.clone(), *next));
                values.push(key);
            }
        }
    }
    values.pop()
}

pub(super) fn state_address(pointer: &SharedAddress) -> MemoryErasedAddressKey {
    let depth = POINTER_READ_KEY_DEPTH.with(|depth| depth.replace(depth.get() + 1));
    let _restore = PointerReadKeyDepth(depth);
    let block = pointer.atom();
    // Existing depth bound and registry authority; never export the offset.
    let read = match block {
        AddressBase::Load(_) if depth < 3 => {
            Address::new(block.clone(), AddressOffset::constant(0))
                .as_loaded_value()
                .map(|read| read.defining_address)
        }
        AddressBase::Symbolic(variable) if depth < 3 => {
            crate::kernel::registered_load_for_variable(variable).map(|(_, source)| source)
        }
        _ => None,
    };
    MemoryErasedAddressKey {
        base: read
            .map(|source| {
                MemoryErasedAddressBaseKey::Read(Box::new(memory_erased_address_key(&source)))
            })
            .unwrap_or_else(|| MemoryErasedAddressBaseKey::Exact(block.clone())),
        offset: Box::new(state_offset(pointer.offset())),
    }
}
pub(super) fn alpha_address<const ALLOW_LOADS: bool>(
    pointer: &SharedAddress,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<AlphaAddressKey> {
    alpha_work_checkpoint(bindings, 1)?;
    Some(AlphaAddressKey {
        base: alpha_address_base_key::<ALLOW_LOADS>(pointer.atom(), bindings, next)?,
        offset: alpha_offset::<ALLOW_LOADS>(pointer.offset(), bindings, next)?,
    })
}
pub(super) fn recorded_value(pointer: &SharedPointer) -> MemoryErasedPointerKey {
    let p = pointer.node();
    let known = p.array.is_known();
    MemoryErasedPointerKey {
        address: state_address(&p.address),
        provenance: state_address(&p.provenance),
        bounds_owner: p.array.opaque_owner().map(state_address),
        bounds: p.array.bounds().map(|e| {
            (
                state_address(&e.start),
                memory_operands::operand(V::Shared(e.width())),
            )
        }),
        bounds_known: known,
        count: crate::kernel::PointerMetadataKey(
            pointer
                .len()
                .map(|count| memory_operands::operand(V::Shared(count))),
        ),
    }
}

pub(super) fn alpha_value<const ALLOW_LOADS: bool>(
    pointer: &SharedPointer,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<AlphaProgramValueKey> {
    alpha_work_checkpoint(bindings, 1)?;
    let p = pointer.node();
    Some(AlphaProgramValueKey::Pointer {
        pointer: alpha_address::<ALLOW_LOADS>(&p.address, bindings, next)?,
        provenance: alpha_address::<ALLOW_LOADS>(&p.provenance, bindings, next)?,
        bounds_known: p.array.is_known(),
        bounds_owner: match p.array.opaque_owner() {
            Some(p) => Some(alpha_address::<ALLOW_LOADS>(p, bindings, next)?),
            None => None,
        },
        bounds: match p.array.bounds() {
            Some(e) => Some((
                alpha_address::<ALLOW_LOADS>(&e.start, bindings, next)?,
                alpha_machine_key::<ALLOW_LOADS>(V::Shared(e.width()), bindings, next)?,
            )),
            None => None,
        },
        count: crate::kernel::PointerMetadataKey(match pointer.len() {
            Some(count) => Some(alpha_machine_key::<ALLOW_LOADS>(
                V::Shared(count),
                bindings,
                next,
            )?),
            None => None,
        }),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{binary, int32_literal, int32_var, read_word, shared_machine};
    use crate::kernel::{
        KernelTermExport, MachineBinaryOp, SubobjectBounds, VerificationSession,
        test_terms::machine_variable,
    };
    fn pointer(offset: AddressOffset) -> Pointer {
        let address = Address::new(AddressBase::Concrete("shared-key".into()), offset);
        Pointer::new(address.clone(), ProgramType::VoidPointer)
            .with_provenance(address.clone())
            .with_bounds(Some(SubobjectBounds::new(
                address,
                &binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    int32_var(Variable(1010002)),
                    int32_literal(4),
                ),
            )))
            .with_bounds_owner(Some(Address::symbolic(Variable(1010001))))
    }

    #[test]
    fn shared_keys_match_native_addresses_metadata_and_widths() {
        let _session = VerificationSession::enter();
        for ty in crate::kernel::machine_integer::FORMATS_32_64 {
            let scalar = shared_machine(ty, machine_variable(ty, Variable(1010003)));
            let scaled = if matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::UInt32) {
                AddressOffset::int32_scaled(scalar, -4)
            } else {
                AddressOffset::int64_scaled(scalar, 8, true)
            };
            let source = pointer(AddressOffset::raw_add(scaled, AddressOffset::constant(3)));
            let shared = source.shared().clone();
            let expected = memory_erased_pointer_key(&source);
            let alpha = alpha_program_value_key_with_bindings::<true>(
                &ProgramValue::Pointer(source.clone()),
                &mut fold_keys::bindings(),
                &mut 0,
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(recorded_value(&shared), expected);
            assert_eq!(
                alpha_value::<true>(&shared, &mut fold_keys::bindings(), &mut 0),
                alpha
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
    #[test]
    fn shared_state_selection_retains_checked_match_and_alpha_state_identity() {
        let _session = VerificationSession::enter();
        let address = crate::kernel::SymbolicMemory::global_pointer("shared-key-load");
        let before = crate::kernel::SymbolicMemory::new().with_block("shared-key-load", 16);
        let after = before.clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        );
        let make = |memory| {
            pointer(AddressOffset::int32_scaled(
                shared_machine(
                    MachineIntegerType::Int32,
                    read_word(
                        crate::kernel::ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                        Box::new(address.clone()),
                        LoadKind::Int32,
                    ),
                ),
                4,
            ))
            .into_shared()
        };
        let a = make(before);
        let b = make(after);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(recorded_value(&a), recorded_value(&b));
        assert!(recorded_value(&a).requires_checked_match());
        assert_ne!(
            alpha_value::<true>(&a, &mut fold_keys::bindings(), &mut 0),
            alpha_value::<true>(&b, &mut fold_keys::bindings(), &mut 0)
        );
        let mut bindings = fold_keys::bindings();
        bindings.state_aware = false;
        assert!(alpha_value::<false>(&a, &mut bindings, &mut 0).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    #[test]
    fn shared_address_keys_preserve_load_depth_and_logical_call_identity() {
        let _session = VerificationSession::enter();
        let memory = crate::kernel::intern_memory(crate::kernel::SymbolicMemory::new());
        let mut source = Address::symbolic(Variable(1010200));
        for _ in 0..6 {
            source = Address::loaded_value(&memory, &source);
            let shared = source.shared().clone();
            assert_eq!(state_address(&shared), memory_erased_address_key(&source));
            assert_eq!(
                alpha_address::<true>(&shared, &mut fold_keys::bindings(), &mut 0),
                alpha_pointer_key_with_bindings::<true>(
                    &source,
                    &mut fold_keys::bindings(),
                    &mut 0
                )
            );
        }
        let make = || {
            Address::new(
                AddressBase::PureFunctionApplication(crate::kernel::SharedPureApplication::intern(
                    "pointer-key-call".into(),
                    vec![],
                )),
                AddressOffset::constant(0),
            )
            .shared()
            .clone()
        };
        let a = make();
        let b = make();
        assert_ne!(a, b);
        assert_eq!(state_address(&a), state_address(&b));
        assert_eq!(
            alpha_address::<true>(&a, &mut fold_keys::bindings(), &mut 0),
            alpha_address::<true>(&b, &mut fold_keys::bindings(), &mut 0)
        );
    }
    #[test]
    fn compact_key_fingerprints_survive_dropping_all_handles() {
        let fingerprint = || {
            let key = memory_erased_address_offset_key(&AddressOffset::constant(1010301).clone());
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            key.hash(&mut hasher);
            hasher.finish()
        };
        assert_eq!(fingerprint(), fingerprint());
    }
    #[test]
    fn shared_offset_binders_use_the_selected_scope() {
        let _session = VerificationSession::enter();
        let make = |v| O::Variable(Variable(v)).into_shared().unwrap();
        let a = make(1010101);
        let b = make(1010102);
        let mut left = fold_keys::bindings();
        left.names.program_values.insert(Variable(1010101), 0);
        let mut right = fold_keys::bindings();
        right.names.program_values.insert(Variable(1010102), 0);
        assert_eq!(
            alpha_offset::<true>(&a, &mut left, &mut 1),
            alpha_offset::<true>(&b, &mut right, &mut 1)
        );
        assert_ne!(
            alpha_offset::<true>(&a, &mut left, &mut 1),
            alpha_offset::<true>(&b, &mut left, &mut 1)
        );
    }
}
#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/fact_keys/pointer_keys.rs");
}
