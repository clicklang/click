//! Complete pointer conditions retain producer payloads separately from their
//! observation identity. Qualifiers and evidence are never erased in producers.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct PointerIdentity {
    address: SharedAddress,
    provenance: SharedAddress,
    bounds_known: bool,
    bounds_owner: Option<SharedAddress>,
    bounds: Option<(SharedAddress, KernelTerm)>,
    /// A wide pointer's element count; hashes nothing when thin.
    count: PointerMetadataKey<KernelTerm>,
}

#[derive(Clone, Debug)]
pub struct KernelPointerEquality {
    arguments: [SharedPointer; 2],
    observation: Option<Arc<[PointerIdentity; 2]>>,
}
impl PartialEq for KernelPointerEquality {
    fn eq(&self, other: &Self) -> bool {
        match (&self.observation, &other.observation) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self.arguments == other.arguments,
            _ => false,
        }
    }
}
impl Eq for KernelPointerEquality {}
impl Hash for KernelPointerEquality {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.observation.is_some().hash(state);
        if let Some(identity) = &self.observation {
            identity.hash(state);
        } else {
            self.arguments.hash(state);
        }
    }
}
impl KernelPointerEquality {
    pub(crate) fn arguments(&self) -> &[SharedPointer; 2] {
        &self.arguments
    }
    pub(crate) fn observe(
        &self,
        mut address: impl FnMut(&SharedAddress) -> SharedAddress,
        mut numeric: impl FnMut(&KernelTerm) -> KernelTerm,
    ) -> Self {
        let observation = self.arguments.each_ref().map(|value| {
            let p = value.node();
            PointerIdentity {
                address: address(&p.address),
                provenance: address(&p.provenance),
                bounds_known: p.array.is_known(),
                bounds_owner: p.array.opaque_owner().map(&mut address),
                bounds: p
                    .array
                    .bounds()
                    .map(|e| (address(&e.start), numeric(e.width()))),
                count: PointerMetadataKey(value.len().map(&mut numeric)),
            }
        });
        Self {
            arguments: self.arguments.clone(),
            observation: Some(Arc::new(observation)),
        }
    }
}

impl SharedPointer {
    pub(crate) fn condition_syntax_equal(&self, other: &Self) -> bool {
        if self == other {
            return true;
        }
        self.node().address.syntax_equal(&other.node().address)
            && self.condition_domains_equal(other)
            && self.condition_counts_equal(other)
    }

    pub(in crate::kernel::primitives) fn condition_domains_equal(&self, other: &Self) -> bool {
        let (a, b) = (self.node(), other.node());
        a.array.is_known() == b.array.is_known()
            && a.provenance.syntax_equal(&b.provenance)
            && opaque_owners_syntax_equal(&a.array, &b.array)
            && self.condition_bounds_equal(other)
    }

    pub(in crate::kernel::primitives) fn equality_kind_with(
        &self,
        other: &Self,
        same_domain: impl FnOnce() -> bool,
    ) -> PointerEqualityKind {
        let (a, b) = (self.node(), other.node());
        // Even against null, a wide pointer compares its element count.
        if a.metadata.is_some() || b.metadata.is_some() {
            return PointerEqualityKind::Complete;
        }
        if a.address.is_null() || b.address.is_null() {
            return PointerEqualityKind::Address;
        }
        if same_domain()
            || (matches!(a.program_type, ProgramType::FunctionPointer(_))
                && matches!(b.program_type, ProgramType::FunctionPointer(_)))
        {
            if a.address.integer_address_word().is_some()
                || b.address.integer_address_word().is_some()
            {
                return PointerEqualityKind::IntegerAddress;
            }
            return PointerEqualityKind::Address;
        }
        PointerEqualityKind::Complete
    }

    /// Whether the two carry syntactically equal element counts. Two thin
    /// pointers do.
    pub(crate) fn condition_counts_equal(&self, other: &Self) -> bool {
        match (self.len(), other.len()) {
            (None, None) => true,
            (Some(a), Some(b)) => crate::kernel::machine_operand_syntax_cmp(
                MachineOperandView::Shared(a),
                MachineOperandView::Shared(b),
            )
            .is_eq(),
            _ => false,
        }
    }
    pub(crate) fn condition_bounds_equal(&self, other: &Self) -> bool {
        match (self.node().array.bounds(), other.node().array.bounds()) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.start.syntax_equal(&b.start)
                    && crate::kernel::machine_operand_syntax_cmp(
                        MachineOperandView::Shared(a.width()),
                        MachineOperandView::Shared(b.width()),
                    )
                    .is_eq()
            }
            _ => false,
        }
    }
    /// Native map_pointers policy: addresses change, bounds width does not.
    /// A wide pointer's element count is replaced by `count`, the caller's
    /// substitution of [`Self::len`], given exactly when the pointer is wide.
    pub(crate) fn map_condition_addresses<E>(
        &self,
        mut map: impl FnMut(&SharedAddress) -> Result<SharedAddress, E>,
        count: Option<KernelTerm>,
    ) -> Result<Self, E> {
        assert_eq!(
            count.is_some(),
            self.len().is_some(),
            "internal error: a wide pointer's substitution maps its element count"
        );
        let mut p = self.node().clone();
        p.metadata = count.map(|count| Arc::new(KernelPointerMetadata::element_count(count)));
        p.address = map(&p.address)?;
        p.provenance = map(&p.provenance)?;
        p.array = match &p.array {
            KernelArrayObject::Allocation => KernelArrayObject::Allocation,
            KernelArrayObject::Opaque(owner) => {
                KernelArrayObject::Opaque(owner.as_ref().map(&mut map).transpose()?)
            }
            KernelArrayObject::Member(member) => {
                KernelArrayObject::Member(Arc::new(KernelMemberArray {
                    bounds: match &member.bounds {
                        Some(e) => Some(KernelSubobjectBounds::new(
                            map(&e.start)?,
                            e.width().clone(),
                        )),
                        None => None,
                    },
                    within: member.within.as_ref().map(&mut map).transpose()?,
                }))
            }
        };
        let result = Self::new(p);
        Ok(if self.same_source_payload(&result) {
            self.clone()
        } else {
            result
        })
    }
}
/// Whether two array objects' opaque names, which are part of identity, are
/// spelled alike.
fn opaque_owners_syntax_equal(a: &KernelArrayObject, b: &KernelArrayObject) -> bool {
    match (a.opaque_owner(), b.opaque_owner()) {
        (None, None) => true,
        (Some(a), Some(b)) => a.syntax_equal(b),
        _ => false,
    }
}

impl KernelTerm {
    pub(in crate::kernel) fn pointer_term_equal(arguments: [Self; 2]) -> Self {
        debug_assert!(
            arguments
                .iter()
                .all(|a| matches!(a.ty(), KernelType::Program(ty) if ty.is_pointer()))
        );
        Self::intern(
            KernelType::Bool,
            KernelTermNode::PointerTermEqual { arguments },
        )
    }

    pub(crate) fn pointer_equal_raw(arguments: [SharedPointer; 2]) -> Self {
        Self::intern(
            KernelType::Bool,
            KernelTermNode::PointerEqual(KernelPointerEquality {
                arguments,
                observation: None,
            }),
        )
    }
}

impl KernelTerm {
    pub(crate) fn pointer_equal(arguments: [SharedPointer; 2]) -> Self {
        let [left, right] = arguments.each_ref();
        match left.equality_kind_with(right, || left.condition_domains_equal(right)) {
            PointerEqualityKind::Complete => Self::pointer_equal_raw(arguments),
            PointerEqualityKind::Address => {
                Self::address_equal([left.node().address.clone(), right.node().address.clone()])
            }
            PointerEqualityKind::IntegerAddress => KernelTerm::integer_address_equality(
                MachineIntegerType::UInt64,
                [&left.node().address, &right.node().address],
            ),
        }
    }

    /// Compare the numeric operands without exposing an address application's
    /// compatibility word. A selected load keeps its own point and decoding.
    pub(crate) fn integer_address_equality(
        format: MachineIntegerType,
        addresses: [&SharedAddress; 2],
    ) -> KernelTerm {
        let words = addresses.map(|address| {
            if let Some(slot) = address.integer_address_operand() {
                if let Some((_, read)) = slot.written_machine_read() {
                    crate::instrumentation::record_deterministic_work(1);
                    return read.producer(format);
                }
                if let Some(root) = slot.producer_root() {
                    return root.with_machine_observation_type(format);
                }
            }
            if address.is_null() {
                Self::machine_word(MachineIntegerType::UInt64, 0)
                    .with_machine_observation_type(format)
            } else {
                KernelTerm::shared_pointer_address_observation(
                    format,
                    address.clone(),
                    AddressObjectClass::NONE,
                )
            }
        });
        KernelTerm::boolean_comparison(format, CompareRelation::Equal, words)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn values() -> Vec<Pointer> {
        let mut values = Vec::new();
        for pointer in [
            Address::symbolic(Variable(999101)),
            Address::null(),
            Address::from_integer_address(crate::kernel::MachineOperandView::Shared(
                &crate::kernel::test_terms::uint64_var(Variable(999102)),
            ))
            .expect("test value reconstructs a numeric address"),
            Address::new(
                AddressBase::ExternalObject(Variable(999101)),
                AddressOffset::constant(0),
            ),
        ] {
            let raw = Pointer::new(pointer, ProgramType::Int32Pointer);
            values.push(raw.clone());
            values.push(raw.clone());
            values.push(raw.clone().with_root_bounds());
            values.push(raw.clone().with_bounds(Some(SubobjectBounds::new(
                Address::symbolic(Variable(999101)),
                &crate::kernel::test_terms::int32_var(Variable(999102)),
            ))));
            values.push(
                raw.clone()
                    .with_provenance(Address::symbolic(Variable(999103))),
            );
            values.push(
                raw.clone()
                    .with_address(raw.with_offset(AddressOffset::raw_add(
                        AddressOffset::constant(0),
                        crate::kernel::test_terms::int32_var_offset(Variable(999102), 4),
                    ))),
            );
        }
        values.push(Pointer::new(
            Address::new(
                AddressBase::FunctionSymbolic(Variable(999101)),
                AddressOffset::constant(0),
            ),
            ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED),
        ));
        values.push(Pointer::new(
            Address::symbolic(Variable(999101)),
            ProgramType::VoidPointer,
        ));
        values
    }
    #[test]
    fn complete_pointer_conditions_preserve_native_identity_and_construction() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = values();
        for a in &values {
            for b in &values {
                let shared = [a.shared().clone(), b.shared().clone()];
                assert_eq!(shared[0].condition_syntax_equal(&shared[1]), a == b);
                let expected = StoredConditionTerm::reduced_pointer_equal(&a.clone(), &b.clone());
                let root = KernelTerm::pointer_equal(shared);
                assert_eq!(
                    format!("{:?}", KernelTermExport::stored_condition(&root).unwrap()),
                    format!("{expected:?}")
                );
                let native = StoredConditionTerm::written_pointer_equal(&a.clone(), &b.clone());
                let root = KernelTermImport::default().stored_condition(&native);
                let shared_condition = StoredConditionTerm::from_root(root.clone()).unwrap();
                assert_eq!(
                    shared_condition.pointer_offset_sides(),
                    native.pointer_offset_sides()
                );
                assert_eq!(
                    shared_condition.true_pointer_offset_sides(),
                    native.true_pointer_offset_sides()
                );
                let stored = native.clone();
                assert_eq!(stored.root(), Some(&root));
                let Some([left, right]) = stored.operand_view().written_pointer_values() else {
                    panic!("expected complete pointer equality");
                };
                assert_eq!(left.shared(), a.shared());
                assert_eq!(right.shared(), b.shared());
                assert!(matches!(root.node(), KernelTermNode::PointerEqual(_)));
                assert_eq!(
                    format!("{:?}", KernelTermExport::stored_condition(&root).unwrap()),
                    format!("{native:?}")
                );
            }
        }
    }
    #[test]
    fn program_pointer_comparisons_keep_the_selected_equality_and_written_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(999131)),
            ProgramType::Int32Pointer,
        );
        let addr = Address::symbolic(Variable(999132));
        let read = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(
                crate::kernel::intern_memory(SymbolicMemory::new()).memory(),
            ),
            &addr,
            LoadKind::Bits64,
            8,
        );
        let wide = |count| {
            pointer
                .clone()
                .with_element_count(crate::kernel::test_terms::uint64_literal(count))
        };
        for (pointer, other) in [
            (pointer.clone(), pointer.clone().with_address(addr)),
            (wide(3), wide(4)),
            (
                pointer.clone(),
                pointer.clone().with_address(
                    Address::from_integer_address(crate::kernel::MachineOperandView::Shared(
                        &crate::kernel::test_terms::uint64_var(read),
                    ))
                    .expect("test value reconstructs a numeric address"),
                ),
            ),
        ] {
            let expected =
                StoredConditionTerm::reduced_pointer_equal(&pointer.clone(), &other.clone());
            for (operator, polarity) in [
                (ComparisonOperator::Equal, true),
                (ComparisonOperator::NotEqual, false),
            ] {
                let Some(Proposition::ConditionIs(condition, truth)) =
                    crate::kernel::spec::program_value_comparison_proposition(
                        &ProgramValue::Pointer(pointer.clone()),
                        operator,
                        &ProgramValue::Pointer(other.clone()),
                    )
                else {
                    panic!("expected a pointer comparison");
                };
                let root = condition.root().unwrap();
                assert_eq!(truth, polarity);
                assert!(!root.has_cached_native_argument());
                assert_eq!(KernelTermExport::stored_condition(root).unwrap(), expected);
            }
        }
    }

    #[test]
    fn integer_address_equality_imports_the_selected_reads_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let cell = Address::symbolic(Variable(999_139));
        let points = [
            ProgramPoint::starting_at(&memory).for_exact_read(),
            ProgramPoint::starting_at(&memory).for_indexed_cell_read(),
        ];
        let reads =
            points.map(|point| KernelMemoryRead::at(point, &cell).written_read(LoadKind::Bits64));
        let addresses = reads.each_ref().map(|read| {
            Address::from_registered_word_address(
                RetainedUInt64::from_read(read.clone()).expect("registered UInt64 read"),
            )
        });
        let addresses = addresses.each_ref().map(Address::shared);
        let operands = addresses.map(|address| address.integer_address_operand().unwrap());
        assert!(
            operands
                .iter()
                .all(|operand| !operand.has_written_machine_output())
        );
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let expected_words = reads.each_ref().map(|read| {
                let (point, cell, kind) = read.written_read_parts();
                KernelTerm::scalar_read_descriptor(format, point, cell, kind).unwrap()
            });
            let expected = KernelTerm::boolean_comparison_raw(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                expected_words,
            );
            let exports = KernelTermExport::machine_export_count();
            let actual = KernelTerm::integer_address_equality(format, addresses);
            assert_eq!(actual, expected);
            assert!(
                operands
                    .iter()
                    .all(|operand| !operand.has_written_machine_output())
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn integer_address_equality_keeps_offset_operands_and_null_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let offset = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Add,
            [
                crate::kernel::test_terms::uint64_var(Variable(999_140)),
                KernelTerm::machine_word(ty, 8),
            ],
        );
        let address = Address::from_integer_address(MachineOperandView::Shared(&offset)).unwrap();
        let slot = address.shared().integer_address_operand().unwrap();
        let null = Address::null();
        let exports = KernelTermExport::machine_export_count();
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let words = [offset.clone(), KernelTerm::machine_word(ty, 0)]
                .map(|root| root.with_machine_observation_type(format));
            let expected = KernelTerm::boolean_comparison_raw(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                words,
            );
            assert_eq!(
                KernelTerm::integer_address_equality(format, [address.shared(), null.shared()]),
                expected,
            );
            assert!(!slot.has_written_machine_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn complete_pointer_conditions_preserve_substitution_domains() {
        let _session = crate::kernel::VerificationSession::enter();
        for value in values() {
            for to in [
                Address::null(),
                Address::symbolic(Variable(999110)),
                Address::new(
                    AddressBase::Symbolic(Variable(999110)),
                    AddressOffset::raw_add(AddressOffset::constant(1), AddressOffset::constant(2)),
                ),
            ] {
                let source = StoredConditionTerm::written_pointer_equal(
                    &value.clone(),
                    &Pointer::new(
                        Address::symbolic(Variable(999111)),
                        ProgramType::Int32Pointer,
                    ),
                );
                for nested in [false, true] {
                    let wrap = |atom: KernelTerm| {
                        if nested {
                            KernelTerm::boolean_equal_raw([
                                atom,
                                KernelTerm::boolean_literal(false),
                            ])
                        } else {
                            atom
                        }
                    };
                    let root =
                        wrap(KernelTermImport::for_exact_field_inputs().stored_condition(&source));
                    let expected =
                        crate::kernel::reasoning::substitute_bitvector_variable_in_condition(
                            &source,
                            Variable(999102),
                            &crate::kernel::test_terms::int32_literal(3),
                        );
                    let actual = crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(&root,Variable(999102),&crate::kernel::test_terms::int32_literal(3)).unwrap();
                    assert_eq!(
                        super::super::written_substitution_result(&actual),
                        super::super::written_substitution_result(&wrap(
                            KernelTermImport::for_exact_field_inputs().stored_condition(&expected)
                        )),
                        "bits {source:?}"
                    );
                    let expected =
                        crate::kernel::reasoning::substitute_pointer_variable_in_proposition(
                            &Proposition::condition_is(source.clone(), true),
                            Variable(999101),
                            &to,
                        );
                    let Proposition::ConditionIs(expected, true) = expected else {
                        panic!("condition");
                    };
                    let actual =
                        crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                            &root,
                            Variable(999101),
                            &to,
                        )
                        .unwrap();
                    assert_eq!(
                        super::super::written_substitution_result(&actual),
                        super::super::written_substitution_result(&wrap(expected.kernel_operand())),
                        "pointer {source:?}, target {to:?}"
                    );
                }
            }
        }
    }
    #[test]
    fn a_pointer_compared_with_null_states_address_equality() {
        // `p == 0` lowers to address equality with null on the right. Every
        // producer of the comparison, native or shared, builds that same
        // term from either operand order, so a produced fact raises and
        // lowers back to itself.
        let _session = crate::kernel::VerificationSession::enter();
        let value = Pointer::new(
            Address::symbolic(Variable(999130)),
            ProgramType::Int32Pointer,
        );
        let null = Pointer::new(Address::null(), ProgramType::Int32Pointer);
        let expected = StoredConditionTerm::written_address_equal(
            &value.address().clone(),
            &null.address().clone(),
        );
        for (left, right) in [(value.clone(), null.clone()), (null, value)] {
            assert_eq!(
                StoredConditionTerm::address_equal(
                    &left.address().clone(),
                    &right.address().clone()
                ),
                expected
            );
            assert_eq!(
                StoredConditionTerm::reduced_pointer_equal(&left.clone(), &right.clone()),
                expected
            );
            let shared =
                KernelTerm::pointer_equal([&left, &right].map(|pointer| pointer.shared().clone()));
            assert_eq!(
                format!("{:?}", KernelTermExport::stored_condition(&shared).unwrap()),
                format!("{expected:?}")
            );
        }
    }
    #[test]
    fn complete_pointer_conditions_observe_semantic_identity_without_erasing_producers() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = Pointer::new(
            Address::symbolic(Variable(999120)),
            ProgramType::Int32Pointer,
        );
        let roots = [value.clone(), value].map(|value| {
            KernelTermImport::default().stored_condition(
                &StoredConditionTerm::written_pointer_equal(
                    &value,
                    &Pointer::new(Address::null(), ProgramType::Int32Pointer),
                ),
            )
        });
        assert_ne!(roots[0], roots[1]);
        assert!(
            BooleanOperandView::Shared(&roots[0])
                .syntax_equal(BooleanOperandView::Shared(&roots[1]))
        );
        let one = KernelTerm::int32_literal(1);
        let zero = KernelTerm::int32_literal(0);
        let observed = roots.map(|guard| {
            SharedMachineIntegerTerm::observe_shared(
                MachineIntegerType::Int32,
                KernelTerm::machine_if_shared(
                    MachineIntegerType::Int32,
                    [guard, one.clone(), zero.clone()],
                ),
            )
            .unwrap()
        });
        assert_eq!(observed[0], observed[1]);
    }
    #[test]
    fn complete_pointer_conditions_observation_keys_match_native_value_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = values();
        let one = KernelTerm::int32_literal(1);
        let zero = KernelTerm::int32_literal(0);
        let observed: Vec<_> = values
            .iter()
            .map(|value| {
                let guard = KernelTermImport::default().stored_condition(
                    &StoredConditionTerm::written_pointer_equal(
                        &value.clone(),
                        &Pointer::new(Address::null(), ProgramType::Int32Pointer),
                    ),
                );
                SharedMachineIntegerTerm::observe_shared(
                    MachineIntegerType::Int32,
                    KernelTerm::machine_if_shared(
                        MachineIntegerType::Int32,
                        [guard, one.clone(), zero.clone()],
                    ),
                )
                .unwrap()
            })
            .collect();
        for (i, a) in values.iter().enumerate() {
            for (j, b) in values.iter().enumerate() {
                assert_eq!(observed[i] == observed[j], a == b, "{a:?} / {b:?}");
            }
        }
    }
    #[test]
    fn complete_pointer_conditions_keep_exact_only_load_authority() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = crate::kernel::SymbolicMemory::new()
            .with_block("complete-read", 4)
            .with_block("complete-other", 4);
        let after = before.clone().store(
            crate::kernel::SymbolicMemory::global_pointer("complete-other"),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let roots = [before, after].map(|memory| {
            let pointer = Address::new(
                AddressBase::Symbolic(Variable(999130)),
                crate::kernel::test_terms::scaled_int32_root(
                    crate::kernel::test_terms::read_root(
                        crate::kernel::MachineIntegerType::Int32,
                        ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                        Box::new(crate::kernel::SymbolicMemory::global_pointer(
                            "complete-read",
                        )),
                        LoadKind::Int32,
                    ),
                    4,
                ),
            );
            KernelTermImport::default().stored_condition(
                &StoredConditionTerm::written_pointer_equal(
                    &Pointer::new(pointer, ProgramType::Int32Pointer),
                    &Pointer::new(Address::null(), ProgramType::Int32Pointer),
                ),
            )
        });
        for allowed in [false, true] {
            let loads = |_: crate::kernel::MachineOperandView<'_>,
                         _: crate::kernel::MachineOperandView<'_>| allowed;
            assert!(
                !crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                    BooleanOperandView::Shared(&roots[0]),
                    BooleanOperandView::Shared(&roots[1]),
                    &loads
                )
            );
            assert!(
                crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                    BooleanOperandView::Shared(&roots[0]),
                    BooleanOperandView::Shared(&roots[0]),
                    &loads
                )
            );
        }
    }
}
