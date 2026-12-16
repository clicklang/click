//! Selected native storage identity for retained Boolean value carriers.
use super::*;

/// A C Boolean keeps its selected carrier. A cast retains the logical
/// condition as a child, while a raw byte keeps its original bits.
#[derive(Clone)]
pub struct RetainedBool {
    root: KernelTerm,
}

impl RetainedBool {
    fn from_root(root: KernelTerm) -> Self {
        Self { root }
    }

    /// A C Boolean byte named directly by a machine variable. The carrier
    /// differs from a byte cast of a logical Boolean variable.
    pub(crate) fn byte_variable(variable: Variable) -> Self {
        Self::from_root(KernelTerm::variable(
            KernelType::Program(ProgramType::UInt8),
            variable,
        ))
    }

    /// Retain the exact integer destination of a Boolean conversion, including
    /// a raw cast whose operand already has a known truth value.
    pub(crate) fn cast(to: MachineIntegerType, condition: &StoredConditionTerm) -> Self {
        Self::from_root(
            KernelTerm::bool_cast(to, condition.kernel_operand()).expect("Boolean operand"),
        )
    }

    /// The Boolean word whose root is `root` exactly as given: a byte-sized
    /// machine root (an unselected read refused), a Boolean cast, or a
    /// Boolean match. Unlike [`Self::from_rewritten_root`], a literal keeps
    /// its bits, so two distinct canonical roots stay distinct.
    pub(in crate::kernel) fn from_exact_root(root: &KernelTerm) -> Option<Self> {
        let admitted = match root.node() {
            KernelTermNode::BoolCast { .. } => true,
            KernelTermNode::Match(_) if root.ty() == &KernelType::Program(ProgramType::Bool) => {
                true
            }
            KernelTermNode::MemoryLoad { .. } => {
                root.ty() == &KernelType::Program(MachineIntegerType::UInt8.program_type())
                    && root.selected_read_load().is_some()
            }
            _ => root.ty() == &KernelType::Program(MachineIntegerType::UInt8.program_type()),
        };
        admitted.then(|| Self::from_root(root.clone()))
    }

    pub(in crate::kernel) fn operand_root(&self) -> &KernelTerm {
        &self.root
    }

    /// A Boolean carrier of `root` exactly as given, malformed or not, for
    /// tests of how evaluation treats carriers it did not build.
    #[cfg(test)]
    pub(in crate::kernel) fn from_test_root(root: KernelTerm) -> Self {
        Self::from_root(root)
    }

    /// Only a logical cast computes a truth value. A raw byte replacement
    /// keeps its exact literal, even when that byte is neither zero nor one.
    pub(in crate::kernel) fn rewritten(&self, root: KernelTerm) -> Self {
        if self.cast_operand().is_some()
            && let Some((_, bits)) = MachineOperandView::Shared(&root).written_literal_bits()
        {
            return Self::literal(bits & 0xff != 0);
        }
        Self::from_root(root)
    }

    pub(in crate::kernel) fn from_match(root: &KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Program(ProgramType::Bool)
            && matches!(root.node(), KernelTermNode::Match(_)))
        .then(|| Self::from_root(root.clone()))
    }

    pub(in crate::kernel) fn literal(value: bool) -> Self {
        Self::from_root(KernelTerm::written_machine_literal(
            MachineIntegerType::UInt8,
            u128::from(value),
        ))
    }

    pub(in crate::kernel) fn from_truth(condition: &StoredConditionTerm) -> Self {
        if let Some(value) = condition.operand_view().constant() {
            return Self::literal(value);
        }
        Self::cast(MachineIntegerType::UInt8, condition)
    }

    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(&self.root)
    }

    pub(in crate::kernel) fn cast_operand(&self) -> Option<(MachineIntegerType, &KernelTerm)> {
        let KernelTermNode::BoolCast {
            destination,
            operand,
        } = self.root.node()
        else {
            return None;
        };
        Some((*destination, operand))
    }

    pub(crate) fn written_literal_bits(&self) -> Option<(MachineIntegerType, u128)> {
        let WrittenMachineLeaf::Literal(format, bits) = self.operand_view().written_leaf()? else {
            return None;
        };
        Some((format, bits))
    }

    pub(crate) fn bool_constant_value(&self) -> Option<bool> {
        let (MachineIntegerType::UInt8, bits @ 0..=1) = self.written_literal_bits()? else {
            return None;
        };
        Some(bits != 0)
    }

    pub(crate) fn written_variable(&self) -> Option<&Variable> {
        self.operand_view().variable()
    }

    pub(crate) fn truth(&self) -> KernelTerm {
        if let Some((_, condition)) = self.cast_operand() {
            return condition.clone();
        }
        let byte = MachineIntegerType::UInt8;
        if let Some(value) = self
            .operand_view()
            .written_literal()
            .and_then(|literal| literal.constant_at(byte))
        {
            return KernelTerm::boolean_literal(value.bits() != 0);
        }
        if let KernelTermNode::Variable(variable) = self.root.node() {
            if crate::kernel::eval::is_load_variable(variable)
                && let Some(read) = crate::kernel::eval::registered_scalar_read_term(variable, byte)
            {
                return KernelTerm::nonzero_byte(read);
            }
            return KernelTerm::nonzero_byte(self.root.with_machine_observation_type(byte));
        }
        if self.root.ty() == &KernelType::Program(ProgramType::Bool)
            && matches!(self.root.node(), KernelTermNode::Match(_))
        {
            return self.root.boolean_match_truth().expect("Boolean match arms");
        }
        if let Some((point, address, kind)) = self.operand_view().written_read_parts()
            && let Some(read) = KernelTerm::scalar_read_descriptor(byte, point, address, kind)
        {
            return KernelTerm::nonzero_byte(read);
        }
        if matches!(
            self.root.node(),
            KernelTermNode::WrittenMachine(_) | KernelTermNode::MachineObservationInput { .. }
        ) {
            return KernelTermImport::default()
                .machine_operator_input(&self.root, byte)
                .expect("retained boolean byte")
                .bool_word_truth();
        }
        self.root.bool_word_truth()
    }

    pub(in crate::kernel) fn matches_written(&self, word: &OldMachineTerm) -> bool {
        if let Some((format, condition)) = self.cast_operand()
            && let OldMachineTerm::BoolCast { to, value } = word
        {
            return format == *to
                && StoredConditionTerm::from_root(condition.clone()).expect("Boolean cast")
                    == *value;
        }
        self.operand_view()
            .same_predicate_operand(MachineOperandView::Old(word))
    }

    pub(in crate::kernel) fn written_key(
        &self,
    ) -> crate::kernel::execution_value::storage_keys::BooleanStorageKey {
        crate::kernel::execution_value::storage_keys::BooleanStorageKey::written(&self.root)
    }
}

impl std::fmt::Debug for RetainedBool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.operand_view().fmt(f)
    }
}

impl PartialEq for RetainedBool {
    fn eq(&self, other: &Self) -> bool {
        self.root == other.root || self.written_key() == other.written_key()
    }
}
impl Eq for RetainedBool {}
impl PartialOrd for RetainedBool {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for RetainedBool {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.written_key().cmp(&other.written_key())
    }
}
impl Hash for RetainedBool {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.written_key().hash(state);
    }
}

impl AtomicConditionKey {
    pub(in crate::kernel) fn machine_predicate(view: BooleanOperandView<'_>) -> Option<Self> {
        let (operator, operands) = view.root().machine_predicate_roots()?;
        Some(Self::MachinePredicate(
            operator,
            Box::new(operands.map(Clone::clone)),
        ))
    }
}

impl StoredConditionTerm {
    /// Borrow word32 leaves with a known read selection and written carrier.
    pub(in crate::kernel) fn borrowed_word32_equality_atoms(
        &self,
    ) -> Option<[MachineOperandView<'_>; 2]> {
        let operands = self.word32_equality_operand_views()?;
        let safe_endpoint = |operand: MachineOperandView<'_>| {
            if let MachineOperandView::Shared(root) = operand
                && !matches!(
                    root.ty(),
                    KernelType::Program(ProgramType::Int32 | ProgramType::UInt32)
                )
            {
                return false;
            }
            if let Some((_, _, kind)) = crate::kernel::api::borrowed_named_atomic_read(operand) {
                return kind.is_word32();
            }
            let plain_written_atom = match operand {
                MachineOperandView::Shared(root) => matches!(
                    root.node(),
                    KernelTermNode::MachineLiteral(_) | KernelTermNode::Variable(_)
                ),
                MachineOperandView::Old(word) => matches!(
                    word,
                    OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_)
                ),
            };
            plain_written_atom
                && (operand
                    .variable()
                    .is_some_and(|variable| !crate::kernel::is_load_variable(variable))
                    || operand.written_literal().is_some_and(|literal| {
                        matches!(
                            literal.written_bits().0,
                            MachineIntegerType::Int32 | MachineIntegerType::UInt32
                        )
                    }))
        };
        operands.into_iter().all(safe_endpoint).then_some(operands)
    }

    /// Loop reconciliation and signed-order evidence can use the selected
    /// operands directly, including compound expressions. The atomic memo
    /// still restricts its endpoints in `borrowed_word32_equality_atoms`.
    pub(in crate::kernel) fn word32_equality_operand_views(
        &self,
    ) -> Option<[MachineOperandView<'_>; 2]> {
        let (
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            operands,
        ) = self.producer_view().comparison()?
        else {
            return None;
        };
        Some(operands)
    }
}

impl<'a> BooleanOperandView<'a> {
    /// Compare the written syntax of Boolean operands in field order.
    pub(in crate::kernel) fn cmp_written(self, other: Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        let mut pending = vec![(self, other)];
        let mut seen = std::collections::HashSet::new();
        let mut left_leaves = std::collections::HashMap::new();
        let mut right_leaves = std::collections::HashMap::new();
        while let Some((left, right)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let (Self::Shared(a), Self::Shared(b)) = (left, right)
                && (a == b || !seen.insert((a.id(), b.id())))
            {
                continue;
            }
            // In written order BoolEqual follows BoolIf, which follows all atoms.
            match (left.equality(), right.equality()) {
                (Some(a), Some(b)) => {
                    pending.extend(a.into_iter().zip(b).rev());
                    continue;
                }
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                _ => {}
            }
            match (left.conditional(), right.conditional()) {
                (Some(a), Some(b)) => {
                    pending.extend(a.into_iter().zip(b).rev());
                    continue;
                }
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                _ => {}
            }
            // Applications follow the other atoms in written order. Their
            // interned argument identity is sufficient for both directions.
            match (left.call_identity(), right.call_identity()) {
                (Some(a), Some(b)) => {
                    let order = a.id.cmp(&b.id);
                    if !order.is_eq() {
                        return order;
                    }
                    continue;
                }
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                _ => {}
            }
            let a = left.written_atom(&mut left_leaves);
            let b = right.written_atom(&mut right_leaves);
            let order = a.cmp(&b);
            if !order.is_eq() {
                return order;
            }
        }
        Ordering::Equal
    }

    fn written_atom<'b>(
        self,
        leaves: &'b mut std::collections::HashMap<u64, AtomicConditionKey>,
    ) -> ConditionIdentity<'b>
    where
        'a: 'b,
    {
        let root = self.root();
        match root.node() {
            KernelTermNode::BoolLiteral(value) => ConditionIdentity::Constant(*value),
            KernelTermNode::Variable(variable) => ConditionIdentity::Variable(variable),
            _ => leaves
                .entry(root.id())
                .or_insert_with(|| {
                    if let Some(key) = root.value_predicate_key() {
                        return key;
                    }
                    if let Some((operator, operands)) =
                        crate::kernel::machine_integer::comparison::written_integer_comparison(self)
                    {
                        return AtomicConditionKey::IntegerComparison(operator, operands);
                    }
                    if let Some(pair) = self.pointer_term_operands() {
                        return AtomicConditionKey::PointerTermEquality(
                            pair.each_ref().map(KernelTerm::condition_storage_key),
                        );
                    }
                    AtomicConditionKey::machine_predicate(self).unwrap_or_else(|| {
                        self.pointer_equality()
                            .expect("written Boolean leaf")
                            .atomic_key()
                    })
                })
                .identity(),
        }
    }
}

impl KernelTerm {
    pub(crate) fn old_boolean_value(&self) -> Option<&ProgramValue> {
        let PureFunctionArgument::Value(value) = self.old_boolean_argument()? else {
            unreachable!("Boolean storage descriptor")
        };
        Some(value)
    }

    pub(crate) fn requires_stored_boolean(&self) -> bool {
        self.ty() == &KernelType::Bool && !matches!(self.node(), KernelTermNode::BoolLiteral(_))
    }

    pub(crate) fn boolean_value(&self) -> Option<ProgramValue> {
        // This owned value may outlive its producer. Caching it on the node
        // itself would make the node own itself.
        if self.requires_stored_boolean() {
            return Some(ProgramValue::Bool(RetainedBool::from_root(
                KernelTerm::bool_cast(MachineIntegerType::UInt8, self.clone())
                    .expect("logical Bool"),
            )));
        }
        self.old_boolean_value().cloned()
    }

    pub(crate) fn old_boolean_argument(&self) -> Option<&PureFunctionArgument> {
        if self.ty() == &KernelType::Program(ProgramType::Bool)
            && let KernelTermNode::Variable(variable) = self.node()
        {
            return Some(
                self.0
                    .argument_leaf
                    .get_or_init(|| {
                        let _conversion = crate::omt_census::enter("old_boolean_variable");
                        Box::new(PureFunctionArgument::Value(ProgramValue::Bool(
                            crate::kernel::RetainedBool::byte_variable(*variable),
                        )))
                    })
                    .as_ref(),
            );
        }
        if self.ty() != &KernelType::Bool {
            return None;
        }
        if let Some(value) = self.0.argument_leaf.get() {
            return Some(value);
        }
        if let KernelTermNode::BoolLiteral(value) = self.node() {
            return Some(
                self.0
                    .argument_leaf
                    .get_or_init(|| {
                        let _conversion = crate::omt_census::enter("old_boolean_literal");
                        Box::new(PureFunctionArgument::Value(ProgramValue::bool_constant(
                            *value,
                        )))
                    })
                    .as_ref(),
            );
        }
        None
    }
}

#[cfg(test)]
mod predicate_key_tests {
    use super::*;
    use std::hash::BuildHasher;

    #[test]
    fn word32_equality_lends_compound_endpoints_without_making_them_atomic() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let name =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(998914));
            let literal = KernelTerm::written_machine_literal(format, 7);
            let sum = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [name, literal.clone()],
            );
            let make = |relation| {
                StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                    format,
                    relation,
                    [sum.clone(), literal.clone()],
                ))
                .unwrap()
            };
            let equal = make(CompareRelation::Equal);
            let exports = KernelTermExport::machine_export_count();
            let Some(
                [
                    MachineOperandView::Shared(left),
                    MachineOperandView::Shared(right),
                ],
            ) = equal.word32_equality_operand_views()
            else {
                panic!("retained compound equality");
            };
            assert_eq!(left, &sum);
            assert_eq!(right, &literal);
            assert!(equal.borrowed_word32_equality_atoms().is_none());
            assert!(!equal.root().unwrap().has_cached_machine_leaf());
            assert!(
                make(CompareRelation::LessThan)
                    .word32_equality_operand_views()
                    .is_none()
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn predicate_keys_keep_the_selected_reads_and_the_written_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998913));
        let format = MachineIntegerType::Int64;
        let exact = point.clone().for_exact_read();
        let indexed = point.for_indexed_cell_read();
        let typed = KernelTerm::shared_scalar_read_descriptor(
            format,
            &indexed,
            address.shared(),
            LoadKind::Bits64,
        );
        let read = crate::kernel::KernelMemoryRead::at(exact.clone(), &address)
            .written_read(LoadKind::Bits64);
        let written = KernelTerm::from_written_word_slot(
            format,
            crate::kernel::WrittenWordSlot::Read(read, Default::default()),
        );
        let make = |root| {
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [root, KernelTerm::written_machine_literal(format, 7)],
            ))
            .unwrap()
        };
        let hashes = std::hash::RandomState::new();
        for order in [
            [(written.clone(), &exact), (typed.clone(), &indexed)],
            [(typed.clone(), &indexed), (written.clone(), &exact)],
        ] {
            let [first, second] = order.each_ref().map(|(root, point)| {
                let condition = make(root.clone());
                let key = AtomicConditionKey::machine_predicate(condition.operand_view()).unwrap();
                let seven = KernelTerm::written_machine_literal(format, 7);
                let expected = ConditionIdentity::machine_predicate(
                    crate::kernel::BitvectorComparisonOp::Compare(format, CompareRelation::Equal),
                    [root, &seven].map(MachineOperandView::Shared),
                );
                assert!(key.identity().cmp(&expected).is_eq());
                assert_eq!(hashes.hash_one(key.identity()), hashes.hash_one(expected));
                let (_, operands) = condition.root().unwrap().machine_predicate_roots().unwrap();
                let (selected, cell, kind) = MachineOperandView::Shared(operands[0])
                    .written_read_parts()
                    .unwrap();
                assert_eq!(selected.is_exact_read(), point.is_exact_read());
                assert!(!condition.root().unwrap().has_cached_machine_leaf());
                assert_eq!(cell, &address);
                assert_eq!(kind, LoadKind::Bits64);
                assert!(selected.written_read_key() == point.written_read_key());
                key
            });
            assert!(first.cmp(&second).is_eq());
            assert_eq!(hashes.hash_one(&first), hashes.hash_one(&second));
        }
    }
}
#[cfg(test)]
mod payload_tests {
    use super::*;

    #[test]
    fn retained_byte_truth_reads_the_cast_and_compound_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let byte = MachineIntegerType::UInt8;
        let guard = StoredConditionTerm::variable(Variable(996_207));
        let cast = KernelTerm::from_written_word_slot(
            byte,
            WrittenWordSlot::BoolCast(byte, guard.clone(), Default::default()),
        );
        let yes = KernelTerm::machine_word(byte, 1);
        let no = KernelTerm::machine_word(byte, 0);
        let selected =
            KernelTerm::fixture_written_choice(byte, guard.clone(), [yes.clone(), no.clone()]);
        let choice = KernelTerm::machine_if_shared(byte, [guard.kernel_operand(), yes, no]);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            RetainedBool::from_root(cast.clone()).truth(),
            guard.kernel_operand()
        );
        assert_eq!(
            RetainedBool::from_root(selected.clone()).truth(),
            KernelTerm::nonzero_byte(choice)
        );
        assert!(!cast.node().written_boolean_cast_has_native_output());
        assert!(!selected.written_compound_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_bool_preserves_written_keys_and_cold_read_selection() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(996_201));
        let condition = StoredConditionTerm::variable(Variable(996_202));
        // Signed literals precede byte literals, then reads, then casts.
        let ranks = [1, 2, 0, 4, 5, 3, 3];
        let exports = KernelTermExport::machine_export_count();
        let byte = MachineIntegerType::UInt8;
        let literal = |format, bits| {
            RetainedBool::from_root(
                KernelTerm::written_machine_literal(format, bits)
                    .with_machine_observation_type(byte),
            )
        };
        let read = |point| {
            RetainedBool::from_root(
                KernelTerm::scalar_read_descriptor(byte, &point, &address, LoadKind::UInt8)
                    .unwrap(),
            )
        };
        let retained = [
            RetainedBool::literal(false),
            literal(byte, 2),
            literal(MachineIntegerType::Int32, 2),
            RetainedBool::cast(MachineIntegerType::Int32, &condition),
            RetainedBool::cast(byte, &condition),
            read(point.clone().for_exact_read()),
            read(point.for_indexed_cell_read()),
        ];
        for (index, value) in retained.iter().enumerate() {
            for (j, other) in retained.iter().enumerate() {
                assert_eq!(
                    value.cmp(other),
                    ranks[index].cmp(&ranks[j]),
                    "{index} vs {j}"
                );
                assert_eq!(value == other, ranks[index] == ranks[j]);
            }
            assert!(!value.operand_root().has_exported_machine_leaf());
            if index >= 5 {
                let (selected, cell, kind) = value.operand_view().written_read_parts().unwrap();
                assert_eq!(selected.is_exact_read(), index == 5);
                assert_eq!(cell, &address);
                assert_eq!(kind, LoadKind::UInt8);
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
