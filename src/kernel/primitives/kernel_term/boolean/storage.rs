//! Selected native storage identity for retained Boolean value carriers.
use super::*;

impl AtomicConditionKey {
    pub(in crate::kernel) fn machine_predicate(view: BooleanOperandView<'_>) -> Option<Self> {
        let (operator, operands) = view.root().machine_predicate_roots()?;
        Some(Self::MachinePredicate(
            operator,
            Box::new(operands.map(Clone::clone)),
        ))
    }
}

fn export_machine_operands(operands: [MachineOperandView<'_>; 2]) -> Box<[OldMachineTerm; 2]> {
    Box::new(operands.map(|operand| operand.written_predicate_operand().into_owned()))
}

#[cfg(test)]
mod predicate_key_tests {
    use super::*;
    use std::hash::BuildHasher;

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
        let written = KernelTerm::owned_written_machine_operand(
            format,
            OldMachineTerm::read_named(exact.clone(), address, LoadKind::Bits64),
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
                let (operator, words) = condition.written_machine_predicate_operands().unwrap();
                let legacy = ConditionIdentity::machine_predicate(operator, words);
                assert!(key.identity().cmp(&legacy).is_eq());
                assert_eq!(hashes.hash_one(key.identity()), hashes.hash_one(legacy));
                let (selected, _, _) = MachineOperandView::from(words[0]).read_point().unwrap();
                assert!(selected.written_read_key() == point.written_read_key());
                key
            });
            assert!(first.cmp(&second).is_eq());
            assert_eq!(hashes.hash_one(&first), hashes.hash_one(&second));
        }
    }
}

impl KernelTerm {
    pub(in crate::kernel) fn cached_predicate_operands(
        &self,
    ) -> Option<(BitvectorComparisonOp, [&OldMachineTerm; 2])> {
        let MachineLeaf::PredicateOperands(operator, operands) = self.0.machine_leaf.0.get()?
        else {
            return None;
        };
        Some((*operator, operands.each_ref()))
    }
}

impl StoredConditionTerm {
    /// Borrow a machine comparison in its producer's written spelling.
    pub(crate) fn written_comparison_operands(
        &self,
    ) -> Option<(MachineIntegerType, CompareRelation, [&OldMachineTerm; 2])> {
        self.producer_view().comparison()?;
        let (operator, operands) = self.written_machine_predicate_operands()?;
        let BitvectorComparisonOp::Compare(format, relation) = operator else {
            return None;
        };
        Some((format, relation, operands))
    }

    pub(in crate::kernel) fn written_word32_equality_operands(
        &self,
    ) -> Option<[&OldMachineTerm; 2]> {
        let (MachineIntegerType::Int32 | MachineIntegerType::UInt32, CompareRelation::Equal, _) =
            self.producer_view().comparison()?
        else {
            return None;
        };
        self.written_comparison_operands()
            .map(|(_, _, operands)| operands)
    }

    /// Borrow the written operands for worklists over native machine terms.
    /// A cold shared predicate retains only its operand pair.
    pub(crate) fn written_machine_predicate_operands(
        &self,
    ) -> Option<(BitvectorComparisonOp, [&OldMachineTerm; 2])> {
        if let Some(cached) = self.root().and_then(KernelTerm::cached_predicate_operands) {
            return Some(cached);
        }
        let root = self.root()?;
        let (op, operands) = BooleanOperandView::Shared(root).machine_predicate()?;
        let MachineLeaf::PredicateOperands(op, operands) =
            root.0.machine_leaf.0.get_or_init(|| {
                MachineLeaf::PredicateOperands(op, export_machine_operands(operands))
            })
        else {
            unreachable!("machine predicate operands");
        };
        Some((*op, operands.each_ref()))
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
        if let Some((operator, operands)) = root.cached_predicate_operands() {
            return ConditionIdentity::machine_predicate(operator, operands);
        }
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
            return Some(ProgramValue::Bool(OldMachineTerm::BoolCast {
                to: MachineIntegerType::UInt8,
                value: StoredConditionTerm::from_root(self.clone()).expect("logical Bool"),
            }));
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
                        Box::new(PureFunctionArgument::Value(ProgramValue::Bool(
                            OldMachineTerm::var(*variable),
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
