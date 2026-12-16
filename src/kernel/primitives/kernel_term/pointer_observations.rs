//! Numeric address observations retain prepared addresses and exact annotations.
use super::*;

use crate::kernel::execution_value::storage_keys::{
    ArrayReadStateKey, PointerStorageKey, pointer_for_root,
};

#[derive(Clone, Debug)]
pub struct KernelObservedPointer {
    source: KernelTerm,
    identity: PointerObservationIdentity,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum PointerObservationIdentity {
    Pointer(PointerStorageKey),
    Array {
        pointer: PointerStorageKey,
        point: Option<ArrayReadStateKey>,
    },
}

impl KernelObservedPointer {
    pub fn source(&self) -> &KernelTerm {
        &self.source
    }
}
impl PartialEq for KernelObservedPointer {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}
impl Eq for KernelObservedPointer {}
impl Hash for KernelObservedPointer {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.identity.hash(state);
    }
}

impl KernelTerm {
    pub(in crate::kernel::primitives) fn observe_pointer_argument(source: &KernelTerm) -> Self {
        let identity = match source.node() {
            KernelTermNode::ArrayReference { point, pointer, .. } => {
                PointerObservationIdentity::Array {
                    pointer: pointer_for_root(pointer),
                    point: point.as_ref().map(ArrayReadStateKey::of),
                }
            }
            _ => PointerObservationIdentity::Pointer(pointer_for_root(source)),
        };
        Self::intern(
            source.ty().clone(),
            KernelTermNode::ObservedPointer(KernelObservedPointer {
                source: source.clone(),
                identity,
            }),
        )
    }

    /// Borrow an address with the written block identity. An inline call
    /// block needs that identity established once in the observing arena.
    pub(in crate::kernel) fn written_integer_address(&self) -> Option<&Address> {
        let KernelTermNode::IntegerAddress { address, .. } = self.node() else {
            return None;
        };
        if let Some(written) = address.borrow_written_address() {
            return Some(written);
        }
        let MachineLeaf::Address(written) =
            self.0.machine_leaf.0.get_or_init(|| {
                MachineLeaf::Address(address.export().expect("address observation"))
            })
        else {
            unreachable!("integer address holds an address")
        };
        Some(written)
    }

    /// Retain the written address, including any producer-owned scaled index.
    pub(in crate::kernel) fn numeric_address_term(
        format: MachineIntegerType,
        address: &Address,
        object_class: AddressObjectClass,
    ) -> Self {
        Self::shared_pointer_address_observation(format, address.shared().clone(), object_class)
    }

    /// The numeric word of a pointer, including a pointer made from an integer.
    pub(in crate::kernel) fn integer_pointer_word(address: &Address) -> Self {
        let format = MachineIntegerType::UInt64;
        // The undisplaced integer-address application owns its UInt64
        // producer. A pointer-integer payload still carries provenance.
        if let Some(root) = address.shared().integer_address_root() {
            return root.clone();
        }
        Self::rewritten_integer_address(format, address, None)
    }

    pub(in crate::kernel) fn rewritten_integer_address(
        format: MachineIntegerType,
        address: &Address,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        if address == &Address::null() {
            Self::machine_word(MachineIntegerType::UInt64, 0).with_machine_observation_type(format)
        } else {
            Self::numeric_address_term(format, address, AddressObjectClass::new(class))
        }
    }

    pub(crate) fn shared_pointer_address_observation(
        format: MachineIntegerType,
        address: SharedAddress,
        object_class: AddressObjectClass,
    ) -> Self {
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::IntegerAddress {
                block_payload: address.atom().block_payload(),
                address,
                object_class: object_class.class(),
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A machine observation of an address is interned per memory arena,
    /// and the observation nodes above an address term cache it. An address
    /// term is therefore shared within its arena and never handed to a later
    /// session while an earlier one still holds it; other terms are shared.
    #[test]
    fn address_observations_reuse_the_written_block_without_exporting_a_word() {
        let _session = crate::kernel::VerificationSession::enter();
        let base = AddressBase::PureFunctionApplication(SharedPureApplication::intern(
            "address_block".into(),
            Vec::new(),
        ));
        let written = Address::new(base.clone(), AddressOffset::constant(7));
        let inline = Address::range_bound(&base, AddressOffset::constant(7));
        assert!(!inline.shared().export_keeps_handle());
        for address in [inline, written.clone()] {
            let root = KernelTerm::numeric_address_term(
                MachineIntegerType::UInt64,
                &address,
                AddressObjectClass::NONE,
            );
            let exports = KernelTermExport::machine_export_count();
            let view = MachineOperandView::Shared(&root);
            let first = view.written_integer_address().unwrap();
            assert_eq!(first, &written);
            assert!(first.shared().export_keeps_handle());
            assert!(
                first
                    .shared()
                    .same_handle(view.written_integer_address().unwrap().shared())
            );
            assert_eq!(
                first.shared().same_handle(address.shared()),
                address.shared().export_keeps_handle()
            );
            assert!(!root.has_exported_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn address_terms_belong_to_their_memory_arena() {
        let address = Address::symbolic(Variable(1024011)).into_shared();
        let format = MachineIntegerType::UInt64;
        let terms = || {
            let numeric = KernelTerm::shared_pointer_address_observation(
                format,
                address.clone(),
                AddressObjectClass::NONE,
            );
            let observed = KernelTerm::intern(
                KernelType::Integer,
                KernelTermNode::MachineObservation {
                    format,
                    operand: numeric.clone(),
                },
            );
            let identity = observed.retained_integer_exact_id().unwrap();
            let variable = KernelTerm::variable(KernelType::Integer, Variable(1024012));
            (numeric, observed, identity, variable)
        };
        let session = crate::kernel::VerificationSession::enter();
        let first = terms();
        assert_eq!(terms(), first, "one arena shares its address terms");
        drop(session);
        let _session = crate::kernel::VerificationSession::enter();
        let (numeric, observed, identity, variable) = terms();
        assert_ne!(numeric, first.0, "a later arena interns its own address");
        assert_ne!(observed, first.1, "and its own observation of it");
        assert_ne!(identity, first.2, "with its own Integer identity");
        assert_eq!(variable, first.3, "terms without an arena stay shared");
    }
    #[test]
    fn pointer_argument_observations_keep_retained_sources() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(1024002)),
            ProgramType::Int32Pointer,
        );
        let source = |class| {
            KernelTerm::shared_pointer_value(
                pointer
                    .clone()
                    .with_declared_object_class(Some(CAccessClass::Scalar(class)))
                    .into_shared(),
            )
        };
        let first = source(CScalarClass::Int);
        let second = source(CScalarClass::Char);
        assert_ne!(first, second);
        let key = KernelTerm::observe_pointer_argument(&first);
        assert_eq!(key, KernelTerm::observe_pointer_argument(&second));
        let KernelTermNode::ObservedPointer(value) = key.node() else {
            panic!("pointer observation");
        };
        assert_eq!(value.source(), &first);
        assert!(!first.has_cached_native_argument());
        assert!(!second.has_cached_native_argument());

        let a = crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new());
        let b = crate::kernel::ProgramPoint::of_memory(
            &SymbolicMemory::new().with_block("local:opaque-array", 4),
        );
        let array = |point| {
            KernelTerm::shared_array_reference(Some(point), first.clone(), ProgramType::Int32)
        };
        let first_array = array(a);
        let second_array = array(b);
        assert_ne!(
            KernelTerm::observe_pointer_argument(&first_array),
            KernelTerm::observe_pointer_argument(&second_array),
        );
        assert!(!first_array.has_cached_native_argument());
        assert!(!second_array.has_cached_native_argument());
    }

    #[test]
    fn integer_address_roots_accept_exact_uint64_arguments_without_materializing_slots() {
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let name = "$integer-address";
        let value = RetainedUInt64::literal(41);
        let root = value.operand_root().clone();
        let typed = |format, root| {
            PureFunctionArgument::from(SharedMachineIntegerTerm::from_shared(format, root).unwrap())
        };
        let argument = typed(UInt64, root.clone());
        let shared = SharedPureApplication::intern(name.into(), vec![argument.clone()]);
        let written = SharedPureApplication::retained_slot_fixture(
            name.into(),
            &[crate::kernel::ApplicationSlot::scalar_fixture(
                ProgramValue::UInt64(value),
            )],
            crate::kernel::DeclaredResultType::none(),
        );
        let slot = written.written_machine_argument(0).unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(shared, written);
        for call in [&shared, &written] {
            assert_eq!(call.integer_address_root(), Some(&root));
            let address = Address::new(
                AddressBase::PureFunctionApplication(call.clone()),
                AddressOffset::constant(0),
            );
            assert_eq!(KernelTerm::integer_pointer_word(&address), root);
            assert!(
                address
                    .offset_by_bytes(1)
                    .shared()
                    .integer_address_root()
                    .is_none()
            );
            assert!(!call.has_native_call_output());
            assert!(!call.has_written_scalar_argument_output(0));
        }
        assert!(!slot.has_written_machine_output());
        assert!(!root.has_machine_leaf_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for call in [
            SharedPureApplication::intern("other".into(), vec![argument.clone()]),
            SharedPureApplication::intern(name.into(), vec![]),
            SharedPureApplication::intern(name.into(), vec![argument.clone(), argument]),
            SharedPureApplication::intern(
                name.into(),
                vec![typed(Int64, KernelTerm::machine_word(Int64, 41))],
            ),
        ] {
            assert!(call.integer_address_root().is_none());
        }
    }

    #[test]
    fn integer_address_observation_recovers_the_word_and_keeps_explicit_object_casts() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let value = Variable(1024003);
        let input = crate::kernel::test_terms::uint64_var(value);
        let pointer = Address::from_integer_address(MachineOperandView::Shared(&input))
            .expect("numeric test address");
        let word = KernelTerm::integer_pointer_word(&pointer);
        assert_eq!(word, input);
        assert_eq!(MachineOperandView::Shared(&word).variable(), Some(&value));
        let cell = Address::symbolic(Variable(1024004));
        let memory = crate::kernel::SymbolicMemory::new();
        let point = crate::kernel::ProgramPoint::starting_at(&memory);
        for at in [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ] {
            let read = KernelMemoryRead::at(at.clone(), &cell).written_read(LoadKind::Bits64);
            let input = RetainedUInt64::from_read(read).unwrap();
            let expected = input.operand_root().clone();
            let written = SharedPureApplication::intern(
                "$integer-address".into(),
                vec![PureFunctionArgument::from(ProgramValue::UInt64(
                    input.clone(),
                ))],
            );
            let address = Address::from_registered_word_address(input);
            let AddressBase::PureFunctionApplication(application) = &address.base else {
                panic!("a selected read is a numeric address");
            };
            assert_eq!(application, &written);
            assert!(matches!(application.descriptor_argument(0),
                Some(PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word))) if word.producer() == &expected
            ));
            let slot = address.shared().integer_address_root().unwrap();
            assert_eq!(slot, &expected);
            let exports = KernelTermExport::machine_export_count();
            let root = KernelTerm::integer_pointer_word(&address);
            assert_eq!(&root, slot);
            assert_eq!(
                MachineOperandView::Shared(&root).written_read_parts(),
                Some((&at, &cell, LoadKind::Bits64))
            );
            assert!(!slot.has_machine_leaf_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }

        let class = CAccessClass::Scalar(CScalarClass::Int);
        let object = KernelTerm::rewritten_integer_address(
            MachineIntegerType::UInt64,
            &pointer,
            Some(class.clone()),
        );
        let (address, annotation) = MachineOperandView::Shared(&object)
            .integer_address_parts()
            .unwrap();
        assert!(address.same_written_producer(pointer.shared()));
        assert_eq!(annotation, Some(&class));

        let null = KernelTerm::integer_pointer_word(&Address::null());
        assert_eq!(MachineOperandView::Shared(&null).uint64_constant(), Some(0));
        assert!(!object.has_cached_machine_leaf());
    }

    #[test]
    fn address_observation_identity_keeps_exact_object_annotations() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(1024001));
        let exports = KernelTermExport::machine_export_count();
        let mut roots = Vec::new();
        for class in [CScalarClass::Int, CScalarClass::Char] {
            let expected = Some(CAccessClass::Scalar(class));
            let root = KernelTerm::rewritten_integer_address(
                MachineIntegerType::UInt64,
                &address,
                expected.clone(),
            );
            let (pointer, annotation) = MachineOperandView::Shared(&root)
                .integer_address_parts()
                .unwrap();
            assert_eq!(pointer.written().unwrap(), &address);
            assert_eq!(annotation, expected.as_ref());
            assert!(!root.has_cached_machine_leaf());
            let selected =
                SharedMachineIntegerTerm::from_retained_input(MachineIntegerType::UInt64, &root)
                    .unwrap();
            let argument = selected.call_operand().unwrap();
            assert_eq!(argument, root);
            let (actual, annotation) = MachineOperandView::Shared(&argument)
                .integer_address_parts()
                .unwrap();
            assert!(actual.same_written_producer(address.shared()));
            assert_eq!(annotation, expected.as_ref());
            assert!(!root.has_exported_machine_leaf());
            roots.push(root);
        }
        assert_ne!(roots[0], roots[1], "exact producer payload differs");
        assert_eq!(
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::UInt64, roots[0].clone()),
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::UInt64, roots[1].clone()),
            "numeric observations ignore object annotations"
        );
        assert_eq!(
            roots[0].scalar_storage_key(),
            roots[1].scalar_storage_key(),
            "numeric storage equality ignores annotations"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
