//! Access observations belong to read descriptors, not reserved variable names.
//! Capture/restore shares persistent roots; selected shared reads use an ID lookup.
use super::*;

type Key = (crate::kernel::program_point::ReadKey, Address, LoadKind);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(super) struct Id(u64);

#[derive(Clone)]
struct Record {
    point: ProgramPoint,
    pointer: Address,
    kind: LoadKind,
    origin: ProgramPoint,
    epoch: u64,
    bytes: u32,
    typed: bool,
    selected: bool,
}

#[derive(Clone, Default)]
pub(super) struct State {
    next: u64,
    keys: imbl::HashMap<Key, Id>,
    records: imbl::HashMap<Id, Record>,
    terms: imbl::HashMap<u64, Id>,
    latest: imbl::HashMap<(u64, Id), (ProgramPoint, Address)>,
    /// The width a read's producer recorded, keyed by the read's identity
    /// and tagged with the load-origin epoch it was recorded in.
    widths: imbl::HashMap<Key, (u64, u32)>,
}

thread_local! {
    static STATE: std::cell::RefCell<State> = Default::default();
}

pub(super) fn capture() -> State {
    STATE.with(|state| state.borrow().clone())
}

pub(super) fn restore(saved: &State) {
    STATE.with(|state| *state.borrow_mut() = saved.clone());
}

pub(super) fn clear() {
    STATE.with(|state| *state.borrow_mut() = State::default());
}

pub(super) fn existing_at(point: &ProgramPoint, pointer: &Address, kind: LoadKind) -> Option<Id> {
    existing_by_key(point.read_key(), pointer, kind)
}

fn existing_by_key(
    key: crate::kernel::program_point::ReadKey,
    pointer: &Address,
    kind: LoadKind,
) -> Option<Id> {
    crate::instrumentation::record_deterministic_work(1);
    STATE.with(|state| {
        state
            .borrow()
            .keys
            .get(&(key, pointer.clone(), kind))
            .copied()
    })
}

/// [`record_at`] of two bare memories, for tests.
#[cfg(test)]
pub(super) fn record(
    memory: &SharedMemory,
    pointer: &Address,
    kind: LoadKind,
    origin: &SharedMemory,
    bytes: u32,
) -> Id {
    record_at(
        &ProgramPoint::at(memory),
        pointer,
        kind,
        &ProgramPoint::at(origin),
        bytes,
    )
}

pub(super) fn record_at(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    origin: &ProgramPoint,
    bytes: u32,
) -> Id {
    record_with_width(point, pointer, kind, origin, bytes, true)
}

pub(super) fn record_untyped_at(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    origin: &ProgramPoint,
) -> Id {
    record_with_width(
        point,
        pointer,
        kind,
        origin,
        kind.unrecorded_access_byte_width(),
        false,
    )
}

fn record_with_width(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    origin: &ProgramPoint,
    bytes: u32,
    typed: bool,
) -> Id {
    crate::instrumentation::record_deterministic_work(1);
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        let mut state = state.borrow_mut();
        let key = (point.read_key(), pointer.clone(), kind);
        if let Some(id) = state.keys.get(&key).copied() {
            refresh_record(
                state.records.get_mut(&id).expect("recorded read"),
                origin,
                epoch,
                bytes,
                typed,
            );
            return id;
        }
        let id = Id(state.next);
        state.next = state
            .next
            .checked_add(1)
            .expect("read observation ID overflow");
        state.keys.insert(key, id);
        state.records.insert(
            id,
            Record {
                point: point.clone(),
                pointer: pointer.clone(),
                kind,
                origin: origin.clone(),
                epoch,
                bytes,
                typed,
                selected: false,
            },
        );
        id
    })
}

fn refresh_record(record: &mut Record, origin: &ProgramPoint, epoch: u64, bytes: u32, typed: bool) {
    let first_typed = typed && !record.typed;
    if first_typed {
        record.bytes = bytes;
    } else if typed {
        record.bytes = record.bytes.max(bytes);
    }
    record.typed |= typed;
    if record.epoch != epoch || first_typed {
        record.origin = origin.clone();
        record.epoch = epoch;
    }
}

/// Records that the read of `pointer` named at `point` accesses `bytes`
/// bytes. One read recorded at two widths keeps the wider.
pub(super) fn record_width(point: &ProgramPoint, pointer: &Address, kind: LoadKind, bytes: u32) {
    // One insert, made as the read is built: part of building it. A point
    // that selects no version names no read and records no width.
    let Some(read) = point.selected_read_key() else {
        return;
    };
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        let mut state = state.borrow_mut();
        let key = (read, pointer.clone(), kind);
        let width = match state.widths.get(&key) {
            Some(&(recorded, known)) if recorded == epoch => known.max(bytes),
            _ => bytes,
        };
        state.widths.insert(key, (epoch, width));
    });
}

/// The width the producer of this read recorded in the current epoch.
pub(super) fn width(point: &ProgramPoint, pointer: &Address, kind: LoadKind) -> Option<u32> {
    crate::instrumentation::record_deterministic_work(1);
    let read = point.selected_read_key()?;
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        state
            .borrow()
            .widths
            .get(&(read, pointer.clone(), kind))
            .and_then(|&(recorded, bytes)| (recorded == epoch).then_some(bytes))
    })
}

pub(super) fn select(id: Id) {
    STATE.with(|state| {
        state
            .borrow_mut()
            .records
            .get_mut(&id)
            .expect("recorded read")
            .selected = true
    });
}

pub(super) fn selected(point: &ProgramPoint, pointer: &Address, kind: LoadKind) -> bool {
    existing_at(point, pointer, kind).is_some_and(|id| {
        STATE.with(|state| {
            state
                .borrow()
                .records
                .get(&id)
                .is_some_and(|read| read.selected)
        })
    })
}

pub(super) fn refresh(id: Id, origin: &ProgramPoint, bytes: u32) {
    crate::instrumentation::record_deterministic_work(1);
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        refresh_record(
            state
                .borrow_mut()
                .records
                .get_mut(&id)
                .expect("registered read observation"),
            origin,
            epoch,
            bytes,
            true,
        )
    });
}

pub(super) fn produced(read: &ScalarReadComparisonIdentity, source: ScalarReadDescriptor<'_>) {
    let (point, _, kind) = read.parts();
    if kind != LoadKind::Bits64 {
        return;
    }
    let Some(id) = existing_at(point, source.address(), kind) else {
        return;
    };
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        state.borrow_mut().latest.insert(
            (epoch, id),
            (source.point().clone(), source.address().clone()),
        );
    });
}

pub(super) fn latest(read: &WrittenMachineRead) -> Option<WrittenMachineRead> {
    let (memory, pointer, kind) = read.written_read_parts();
    let id = existing_at(memory, pointer, kind)?;
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        state
            .borrow()
            .latest
            .get(&(epoch, id))
            .map(|(memory, pointer)| {
                crate::kernel::KernelMemoryRead::new(memory.clone(), pointer.shared().clone())
                    .written_read(kind)
            })
    })
}

pub(super) fn remember_term(term: &crate::kernel::KernelTerm, id: Id) {
    STATE.with(|state| {
        state.borrow_mut().terms.insert(term.id(), id);
    });
}

pub(super) fn bytes(id: Id) -> Option<u32> {
    STATE.with(|state| {
        state
            .borrow()
            .records
            .get(&id)
            .filter(|record| record.typed)
            .map(|record| record.bytes)
    })
}

pub(super) fn origin_for_cell(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<SharedMemory> {
    let id = existing_at(point, pointer, kind)?;
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        let state = state.borrow();
        let record = state.records.get(&id)?;
        // An entry read can first be named from a materialized entry
        // view. Both views are at the same point, and the setup edges in
        // the arena add no execution history for framing.
        let same_entry =
            point.is_entry_read() && point.memory_point_id() == record.origin.memory_point_id();
        (record.epoch == epoch && !same_entry).then(|| record.origin.seen_memory())
    })
}

pub(super) fn observation(id: Id) -> Option<ScalarReadObservation> {
    crate::instrumentation::record_deterministic_work(1);
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    STATE.with(|state| {
        state
            .borrow()
            .records
            .get(&id)
            .map(|record| ScalarReadObservation {
                point: record.point.clone(),
                pointer: record.pointer.clone(),
                kind: record.kind,
                bytes: record.bytes,
                origin: (record.epoch == epoch).then(|| record.origin.clone()),
            })
    })
}

pub(super) fn for_variable(variable: &Variable) -> Option<ScalarReadObservation> {
    let id = LOAD_VARIABLE_REGISTRY
        .with(|registry| registry.borrow().get(variable).map(|read| read.observation))?;
    observation(id)
}

pub(super) fn for_operand(
    operand: crate::kernel::MachineOperandView<'_>,
) -> Option<ScalarReadObservation> {
    use crate::kernel::MachineOperandView;
    if let Some(variable) = operand.variable() {
        return for_variable(variable);
    }
    let (point, pointer, kind) = operand.written_read_parts()?;
    let term = match operand {
        MachineOperandView::Shared(term) => Some(term),
        MachineOperandView::Old(_) => None,
    };
    for_read_parts(point, pointer, kind, term)
}

pub(super) fn for_read_parts(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    term: Option<&crate::kernel::KernelTerm>,
) -> Option<ScalarReadObservation> {
    let cached =
        term.and_then(|term| STATE.with(|state| state.borrow().terms.get(&term.id()).copied()));
    // Inspection is not an access observation. In particular, retaining the
    // conservative width of an unseen descriptor would widen a later typed
    // producer, and retaining this state would steal its first live origin.
    let Some(id) = cached.or_else(|| existing_at(point, pointer, kind)) else {
        return Some(ScalarReadObservation {
            point: point.clone(),
            pointer: pointer.clone(),
            kind,
            bytes: load_term_access_width_at(point, pointer, kind),
            origin: Some(point.clone()),
        });
    };
    if cached.is_none()
        && let Some(term) = term
    {
        remember_term(term, id);
    }
    let mut selected = observation(id)?;
    selected.point = point.clone();
    selected.pointer = pointer.clone();
    Some(selected)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTerm, MachineOperandView, VerificationSession};

    #[test]
    fn typed_read_observation_returns_the_selected_declaration_at_its_point() {
        use crate::kernel::{LocalBindingId, LocalFunctionId, LocalStorageInstance};
        let declarations = [
            ("before", ProgramType::Int32),
            ("after", ProgramType::Int64),
        ];
        for order in [[0, 1], [1, 0]] {
            let _session = VerificationSession::enter();
            let addresses = declarations.map(|(name, ty)| {
                let binding = LocalBindingId::new(
                    LocalFunctionId::new(None, "read".into()),
                    false,
                    0,
                    Some(name.into()),
                );
                binding.initialize_program_type(ty);
                Address::new(
                    AddressBase::AutomaticLocal {
                        binding,
                        instance: LocalStorageInstance::Implicit,
                    },
                    AddressOffset::constant(0),
                )
            });
            assert_eq!(addresses[0], addresses[1]);
            let memory = SymbolicMemory::new();
            let site = ProgramPoint::starting_at(&memory).for_exact_read();
            let origin = ProgramPoint::starting_at(&memory);
            let kind = LoadKind::Bits64;
            record_at(&site, &addresses[order[0]], kind, &origin, 4);
            let roots = order.map(|i| {
                KernelTerm::scalar_read_descriptor(
                    MachineIntegerType::UInt64,
                    &site,
                    &addresses[i],
                    kind,
                )
                .unwrap()
            });
            let offsets = roots.each_ref().map(|root| {
                let index =
                    SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, root.clone())
                        .unwrap();
                AddressOffset::int64_scaled(index, 4, true)
            });
            assert_eq!(offsets[0], offsets[1]);
            assert!(offsets[0].shared().syntax_equal(offsets[1].shared()));
            for warm in [false, true] {
                for (slot, i) in order.into_iter().enumerate() {
                    let root = &roots[slot];
                    if warm {
                        root.machine_read_leaf().unwrap();
                    }
                    let observation = for_operand(MachineOperandView::Shared(root)).unwrap();
                    assert_eq!(observation.point.read_version_id(), site.read_version_id());
                    assert_eq!(observation.point.seen_memory(), site.seen_memory());
                    assert_eq!(
                        observation.origin.as_ref().and_then(ProgramPoint::id),
                        origin.id()
                    );
                    assert_eq!((observation.kind, observation.bytes), (kind, 4));
                    let AddressBase::AutomaticLocal { binding, .. } = &observation.pointer.base
                    else {
                        panic!("expected an automatic local")
                    };
                    assert_eq!(
                        (binding.spelling(), binding.program_type()),
                        (Some(declarations[i].0), Some(declarations[i].1))
                    );
                    let target = 1 - i;
                    let mut rewrite =
                        crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_exact(
                            &addresses[i],
                            &addresses[target],
                        );
                    let rewritten = rewrite.shared_machine_operand(root).unwrap();
                    let (point, cell, selected_kind) = MachineOperandView::Shared(&rewritten)
                        .written_read_parts()
                        .unwrap();
                    assert!(point.written_read_key() == site.written_read_key());
                    assert_eq!(selected_kind, kind);
                    let AddressBase::AutomaticLocal { binding, .. } = &cell.base else {
                        panic!("expected the replacement declaration")
                    };
                    assert_eq!(
                        (binding.spelling(), binding.program_type()),
                        (Some(declarations[target].0), Some(declarations[target].1))
                    );
                    assert_eq!(root.has_cached_machine_leaf(), warm);
                }
            }
        }
    }

    #[test]
    fn indexed_read_retains_its_observation_point() {
        use crate::kernel::KernelTermExport;

        let _session = VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let local = SymbolicMemory::local_pointer("unrelated");
        let state = entry
            .clone()
            .with_memory(entry.memory().clone().with_block(local.base.clone(), 4));
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let origin = state.program_point();
        let version = origin
            .entry_integer_version(&pointer, LoadKind::Int32)
            .expect("the unrelated block leaves the caller's cell at entry");
        assert_ne!(origin.id(), version.id());

        let path = evaluate_retained_indexed_read(
            version,
            &origin,
            pointer.clone(),
            ProgramType::Int32,
            ExecutionFacts::new(),
            vec![],
        );
        let ExpressionOutcome::Value(ExecutionValue::Shared(read)) = path.outcome else {
            panic!("expected a retained entry word");
        };
        let observed = for_operand(MachineOperandView::Shared(&read)).unwrap();
        assert_eq!((observed.kind, observed.bytes), (LoadKind::Int32, 4));
        assert!(
            observed
                .pointer
                .shared()
                .same_written_producer(pointer.shared())
        );
        assert!(!read.has_cached_machine_leaf());
        assert_eq!(observed.point.read_version_id(), entry.program_point_id());
        assert_eq!(observed.origin.and_then(|point| point.id()), origin.id());

        let version = origin
            .entry_integer_version(&pointer, LoadKind::UInt32)
            .expect("the unsigned read also selects the entry cell");
        let exports = KernelTermExport::machine_export_count();
        let path = super::evaluate_program_indexed_read(
            version.clone(),
            &origin,
            pointer.clone(),
            ProgramType::UInt32,
            ExecutionFacts::new(),
            vec![],
        );
        let ExpressionOutcome::Value(ExecutionValue::Shared(read)) = path.outcome else {
            panic!("expected the program's retained read");
        };
        // An owned 32-bit read is its typed descriptor.
        assert!(matches!(
            read.integer_read_form(),
            Some(crate::kernel::IntegerReadForm::Descriptor { .. })
        ));
        let read = read
            .owned_integer_read()
            .expect("the program read must hold its selected load");
        let (point, address, kind) = read.written_read_parts();
        assert!(point.written_read_key() == version.written_read_key());
        assert_eq!(address, &pointer);
        assert_eq!(kind, LoadKind::UInt32);
        assert!(read.is_registered());
        assert_eq!(for_read_parts(point, address, kind, None).unwrap().bytes, 4);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn cell_origin_lookup_preserves_float_width_and_epoch() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(998_708));
        let memory = intern_memory(SymbolicMemory::new());
        let origin = intern_memory(SymbolicMemory::new().with_block("float-origin", 8));
        let point = ProgramPoint::at(&memory);
        record_at(
            &point,
            &address,
            LoadKind::Float32,
            &ProgramPoint::at(&origin),
            4,
        );
        assert_eq!(
            origin_for_cell(&point, &address, LoadKind::Float32),
            Some(origin)
        );
        assert_eq!(origin_for_cell(&point, &address, LoadKind::Float64), None);
        begin_load_origin_epoch();
        assert_eq!(origin_for_cell(&point, &address, LoadKind::Float32), None);
    }

    #[test]
    fn a_wider_observation_of_an_untyped_read_stays_conservative() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let pointer = Address::symbolic(Variable(998_709));
        let untyped = canonical_scalar_read(&crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            pointer.clone(),
            LoadKind::Int32,
        ));
        assert_eq!(
            for_operand(MachineOperandView::Old(&untyped))
                .unwrap()
                .bytes,
            8
        );
        // A genuine wider observation remains conservative when a narrower
        // producer later names the same descriptor.
        let OldMachineTerm::MemoryLoad(selected, address, kind) = &untyped else {
            unreachable!()
        };
        record(&selected.seen_memory(), address, *kind, &memory, 8);
        record(&selected.seen_memory(), address, *kind, &memory, 4);
        assert_eq!(
            for_operand(MachineOperandView::Old(&untyped))
                .unwrap()
                .bytes,
            8
        );
    }

    #[test]
    fn inspecting_an_unobserved_read_does_not_capture_its_width_or_origin() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let pointer = Address::symbolic(Variable(998_707));
        let read = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            pointer.clone(),
            LoadKind::Int32,
        );
        assert_eq!(
            for_operand(MachineOperandView::Old(&read)).unwrap().bytes,
            8
        );
        assert!(
            existing_at(
                MachineOperandView::Old(&read).read_point().unwrap().0,
                &pointer,
                LoadKind::Int32
            )
            .is_none()
        );
        let live = intern_memory(memory.memory().clone().store(
            pointer.offset_by_bytes(16),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(1u32.into())),
        ));
        record(&memory, &pointer, LoadKind::Int32, &live, 4);
        let observed = for_operand(MachineOperandView::Old(&read)).unwrap();
        assert_eq!(observed.bytes, 4);
        assert_eq!(observed.origin, Some(ProgramPoint::at(&live)));
    }

    fn cyclic_frame_read(index: u64) -> (Proposition, Variable) {
        let pointer = Address::new(
            format!("local:frame-origin-{index}").into(),
            AddressOffset::constant(0),
        );
        let memory = intern_memory(SymbolicMemory::new().with_block(pointer.base.clone(), 4));
        let read = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            pointer.clone(),
            LoadKind::Int32,
        );
        let bound = Variable(998_800 + index);
        let range = MemoryRange::new_with_element_width(
            Address::new("frame-target".into(), AddressOffset::constant(0)),
            crate::kernel::MachineOperandView::Old(&0u32.into()),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::add_at(
                MachineIntegerType::Int32,
                read.clone(),
                OldMachineTerm::var(bound),
            )),
            4,
        );
        let origin = intern_memory(memory.memory().clone().with_call_memory_havoc(
            Variable(999_800 + index),
            &[range],
            &PureFactContext::new(),
            None,
        ));
        // The local read survives a havoc of another block. Its live origin
        // contains a range bound that refers to the same structural version.
        record(&memory, &pointer, LoadKind::Int32, &origin, 4);
        (
            Proposition::condition_is(StoredConditionTerm::int32_equal(read, 0u32.into()), true),
            bound,
        )
    }

    #[test]
    fn frame_collection_terminates_on_cyclic_observation_origins_and_keeps_bounds() {
        let _session = VerificationSession::enter();
        let (proposition, bound) = cyclic_frame_read(0);
        let collect = || {
            let mut variables = std::collections::BTreeSet::new();
            crate::kernel::reasoning::variable_collection::collect_proposition_frame_variables(
                &proposition,
                &mut variables,
            );
            variables
        };
        let first = collect();
        assert!(first.contains(&bound));
        assert_eq!(collect(), first, "visited states belong to one collection");
        assert_eq!(load_variable_registry_len(), 0);
    }

    #[test]
    fn structural_observations_need_no_reserved_name_and_restore_branch_metadata() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let pointer = Address::symbolic(Variable(998_701));
        let read = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &crate::kernel::ProgramPoint::at(&memory),
            &pointer,
            LoadKind::Int32,
        )
        .unwrap();
        let id = record(&memory, &pointer, LoadKind::Int32, &memory, 4);
        remember_term(&read, id);
        let observe = |read: &KernelTerm| for_operand(MachineOperandView::Shared(read)).unwrap();
        assert_eq!(load_variable_registry_len(), 0);
        assert_eq!(observe(&read).bytes, 4);
        let other_format = read.with_machine_observation_type(MachineIntegerType::UInt32);
        assert_eq!(observe(&other_format).bytes, 4);
        let saved = capture_load_variable_registry();
        begin_load_origin_epoch();
        assert!(observe(&other_format).origin.is_none());
        let later = intern_memory(memory.memory().clone().store(
            pointer.offset_by_bytes(16),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(1u32.into())),
        ));
        record(&memory, &pointer, LoadKind::Int32, &later, 8);
        assert_eq!(observe(&read).bytes, 8);
        assert_eq!(
            observe(&other_format).origin,
            Some(ProgramPoint::at(&later))
        );
        restore_load_variable_registry(&saved);
        assert_eq!(observe(&read).bytes, 4);
        assert_eq!(
            observe(&other_format).origin,
            Some(ProgramPoint::at(&memory))
        );
        assert_eq!(load_variable_registry_len(), 0);
    }

    #[test]
    fn equal_memory_at_distinct_points_does_not_share_access_observations() {
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let second = ProgramPoint::starting_at(&memory).for_exact_read();
        let pointer = Address::symbolic(Variable(998_707));
        let kind = LoadKind::Bits64;
        assert_eq!(first.seen_memory(), second.seen_memory());
        let first_id = record_at(&first, &pointer, kind, &first, 4);
        let second_id = record_at(&second, &pointer, kind, &second, 8);
        assert_ne!(first_id, second_id);
        let first_read =
            crate::kernel::OldMachineTerm::read_named(first.clone(), pointer.clone(), kind);
        let second_read = crate::kernel::OldMachineTerm::read_named(second, pointer.clone(), kind);
        let observe = |read| for_operand(MachineOperandView::Old(read)).unwrap().bytes;
        assert_eq!(observe(&first_read), 4);
        assert_eq!(observe(&second_read), 8);
        produced(
            &ScalarReadComparisonIdentity::new(first, &pointer, kind),
            ScalarReadDescriptor::from_term(&second_read).unwrap(),
        );
        let first_read = WrittenMachineRead::from_word(first_read).unwrap();
        let second_read = WrittenMachineRead::from_word(second_read).unwrap();
        let latest_read = latest(&first_read).unwrap();
        assert_eq!(
            latest_read.written_read_parts(),
            second_read.written_read_parts()
        );
        assert_eq!(latest_read, second_read);
        assert_eq!(latest(&second_read), None);
    }

    #[test]
    fn structural_observations_distinguish_read_kind_and_state() {
        let _session = VerificationSession::enter();
        let pointer = Address::symbolic(Variable(998_702));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(SymbolicMemory::new().store(
            pointer.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(1u32.into())),
        ));
        let first = record(&before, &pointer, LoadKind::Int32, &before, 4);
        let other_kind = record(&before, &pointer, LoadKind::Int16, &before, 2);
        let other_time = record(&after, &pointer, LoadKind::Int32, &after, 8);
        assert_ne!(first, other_kind);
        assert_ne!(first, other_time);
        assert_eq!(bytes(first), Some(4));
        assert_eq!(bytes(other_kind), Some(2));
        assert_eq!(bytes(other_time), Some(8));
        let narrow_access = record(
            &before,
            &pointer.offset_by_bytes(16),
            LoadKind::Int32,
            &before,
            2,
        );
        assert_eq!(bytes(narrow_access), Some(2));
        assert_eq!(load_variable_registry_len(), 0);
    }

    #[test]
    fn ordinary_integer_producers_retain_reads_without_reserved_variables() {
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let pointer = Address::symbolic(Variable(998_704));
        for ty in [
            ProgramType::Int8,
            ProgramType::UInt8,
            ProgramType::Int16,
            ProgramType::UInt16,
            ProgramType::Int32,
            ProgramType::UInt32,
            ProgramType::Int64,
            ProgramType::UInt64,
            ProgramType::Int128,
            ProgramType::UInt128,
        ] {
            let mut facts = ExecutionFacts::new();
            let value = canonicalized_symbolic_load_value_with_identity(
                &memory,
                ReadContext::at(&ProgramPoint::of_memory(&memory)),
                &pointer,
                ty,
                &mut facts,
                &PureFactContext::new(),
                None,
                LoadPurpose::Logical,
            )
            .expect("integer read");
            let read = crate::kernel::spec::program_value_bitvector_input(value.numeric_value())
                .expect("scalar term");
            let (retained_state, address, kind) = read
                .written_read_parts()
                .unwrap_or_else(|| panic!("{ty:?} must retain its read"));
            assert_eq!(address, &pointer);
            assert_eq!(Some(kind), LoadKind::of_type(ty));
            let expected = canonical_read_of_load(retained_state.seen_memory(), &pointer, kind);
            assert_eq!(
                read.written_read_parts(),
                Some(expected.written_read_parts())
            );
            assert!(facts.is_empty());
            assert_eq!(load_variable_registry_len(), 0);
        }
    }

    #[test]
    fn selecting_a_read_keeps_its_address_when_another_read_was_stored_there() {
        let _session = VerificationSession::enter();
        let source = Address::symbolic(Variable(998_705));
        let destination = Address::symbolic(Variable(998_706));
        let memory = intern_memory(SymbolicMemory::new());
        use crate::kernel::test_terms::{canonical_load, int32_value};
        let held = canonical_load(memory.clone(), &source, LoadKind::Int32);
        let after = intern_memory(
            memory
                .memory()
                .clone()
                .store(destination.clone(), int32_value(held.clone())),
        );
        let read = canonical_load(after, &destination, LoadKind::Int32);
        let observed = MachineOperandView::Shared(&read);
        assert!(
            matches!(observed.written_read_parts(), Some((_, pointer, LoadKind::Int32)) if pointer == &destination)
        );
        assert_ne!(read, held);
        let value = with_read_over_write_operand(observed, |value| {
            Some(KernelTerm::written_machine_operand_view(
                crate::kernel::MachineIntegerType::Int32,
                value,
            ))
        });
        assert_eq!(value, Some(held));
        assert_eq!(load_variable_registry_len(), 0);
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/kernel/eval/memory_loads/read_observations/tests.rs");
    }
}
