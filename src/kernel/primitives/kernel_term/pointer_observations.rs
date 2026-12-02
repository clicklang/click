//! Numeric address observations retain prepared addresses and exact annotations.
use super::*;

use crate::kernel::execution_value::storage_keys::{PointerStorageKey, pointer_for_root};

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
        point: Option<ProgramPoint>,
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
                    point: point.clone(),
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

    /// A written numeric address uses a shared observation when its indices
    /// are admitted. Opaque indices keep the exact native leaf.
    pub(in crate::kernel) fn numeric_address_term(
        format: MachineIntegerType,
        address: &Address,
        object_class: AddressObjectClass,
    ) -> Self {
        if let Some(shared) = Self::scalar_read_address(address) {
            Self::shared_pointer_address_observation(format, shared, object_class)
        } else {
            Self::imported_scalar(
                format.program_type(),
                &OldMachineTerm::IntegerAddress(Box::new(address.clone()), object_class),
            )
        }
    }

    /// The numeric word of a pointer, including a pointer made from an integer.
    pub(in crate::kernel) fn integer_pointer_word(address: &Address) -> Self {
        let format = MachineIntegerType::UInt64;
        if let Some(bits) = address.integer_address_bits() {
            Self::retained_machine_operand(format, MachineOperandView::Old(bits))
        } else {
            Self::rewritten_integer_address(format, address, None)
        }
    }

    pub(in crate::kernel) fn rewritten_integer_address(
        format: MachineIntegerType,
        address: &Address,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> Self {
        if address == &Address::null() {
            Self::retained_machine_operand(
                format,
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
            )
        } else {
            Self::numeric_address_term(format, address, AddressObjectClass::new(class))
        }
    }

    /// Read the single word required by a native cast or rewrite result.
    pub(in crate::kernel) fn written_object_pointer_word(
        format: MachineIntegerType,
        address: &Address,
        class: Option<crate::kernel::effective_type::CAccessClass>,
    ) -> OldMachineTerm {
        let word = Self::rewritten_integer_address(format, address, class);
        word.written_machine_atom()
            .or_else(|| word.machine_conversion_leaf().cloned())
            .expect("pointer observation or folded null")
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
    fn integer_address_observation_recovers_the_word_and_keeps_explicit_object_casts() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let value = Variable(1024003);
        let pointer = Address::from_integer_address(OldMachineTerm::Variable(value));
        let word = KernelTerm::integer_pointer_word(&pointer);
        assert_eq!(MachineOperandView::Shared(&word).variable(), Some(&value));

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
        let mut roots = Vec::new();
        for class in [CScalarClass::Int, CScalarClass::Char] {
            let expected = Some(CAccessClass::Scalar(class));
            let native = OldMachineTerm::IntegerAddress(
                Box::new(address.clone()),
                AddressObjectClass::new(expected.clone()),
            );
            let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &native);
            let (pointer, annotation) = MachineOperandView::Shared(&root)
                .integer_address_parts()
                .unwrap();
            assert_eq!(pointer.written().unwrap(), &address);
            assert_eq!(annotation, expected.as_ref());
            assert!(!root.has_cached_machine_leaf());
            let OldMachineTerm::IntegerAddress(_, actual) =
                KernelTermExport::machine(&root).unwrap()
            else {
                panic!("address");
            };
            assert_eq!(actual.class(), expected);
            roots.push(root);
        }
        assert_ne!(roots[0], roots[1], "exact producer payload differs");
        assert_eq!(
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::UInt64, roots[0].clone()),
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::UInt64, roots[1].clone()),
            "numeric observations ignore object annotations"
        );
        assert_eq!(
            KernelTermExport::machine(&roots[0]).unwrap(),
            KernelTermExport::machine(&roots[1]).unwrap(),
            "native numeric equality ignores annotations"
        );
    }
}
