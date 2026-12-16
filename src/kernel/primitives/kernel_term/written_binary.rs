//! One typed operand of a binary operator crossing a written word boundary.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

#[derive(Clone)]
pub struct StoredBinaryOperand(Arc<BinaryOperandData>);

struct BinaryOperandData {
    root: KernelTerm,
    written: OnceLock<OldMachineTerm>,
    key: OnceLock<ScalarStorageKey>,
}

impl StoredBinaryOperand {
    pub(in crate::kernel) fn new(root: KernelTerm) -> Self {
        Self(Arc::new(BinaryOperandData {
            root,
            written: OnceLock::new(),
            key: OnceLock::new(),
        }))
    }

    pub(crate) fn root(&self) -> &KernelTerm {
        &self.0.root
    }

    pub(crate) fn written(&self) -> &OldMachineTerm {
        let root = self.root();
        if let Some(input) = root.retained_machine_input() {
            return input;
        }
        self.0.written.get_or_init(|| {
            root.written_atom_or_address()
                .or_else(|| {
                    root.cache_descriptor_read()
                        .map(|read| read.clone().into_word())
                })
                .or_else(|| root.written_machine_input().cloned())
                .or_else(|| root.written_operator())
                .unwrap_or_else(|| KernelTermExport::machine(root).expect("written binary operand"))
        })
    }

    pub(in crate::kernel) fn compare_roots(left: &KernelTerm, right: &KernelTerm) -> Ordering {
        if left == right {
            return Ordering::Equal;
        }
        let leaf = |root: &KernelTerm| MachineOperandView::Shared(root).written_leaf();
        if let (Some(a), Some(b)) = (leaf(left), leaf(right)) {
            return a.cmp(&b);
        }
        fn address(root: &KernelTerm) -> Option<&SharedAddress> {
            match root.node() {
                KernelTermNode::IntegerAddress { address, .. } => Some(address),
                node => match node.written_word_slot()? {
                    WrittenWordSlot::Address(pointer, _, _) => Some(pointer.shared()),
                    _ => None,
                },
            }
        }
        if let (Some(a), Some(b)) = (address(left), address(right)) {
            use crate::kernel::execution_value::storage_keys::AddressKey;
            return a.atom().cmp(b.atom()).then_with(|| {
                match (a.offset().node(), b.offset().node()) {
                    (KernelAddressOffset::Constant(a), KernelAddressOffset::Constant(b)) => {
                        a.cmp(b)
                    }
                    (KernelAddressOffset::Constant(_), _) => Ordering::Less,
                    (_, KernelAddressOffset::Constant(_)) => Ordering::Greater,
                    _ => AddressKey::shared(a).cmp(&AddressKey::shared(b)),
                }
            });
        }
        ScalarStorageKey::written_arithmetic_child(left)
            .cmp(&ScalarStorageKey::written_arithmetic_child(right))
    }

    pub(in crate::kernel) fn key(&self) -> &ScalarStorageKey {
        self.0
            .key
            .get_or_init(|| ScalarStorageKey::written_arithmetic_child(self.root()))
    }
}
impl AsRef<OldMachineTerm> for StoredBinaryOperand {
    fn as_ref(&self) -> &OldMachineTerm {
        self.written()
    }
}
impl std::ops::Deref for StoredBinaryOperand {
    type Target = OldMachineTerm;
    fn deref(&self) -> &Self::Target {
        self.written()
    }
}
impl std::fmt::Debug for StoredBinaryOperand {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.written().fmt(f)
    }
}
impl PartialEq for StoredBinaryOperand {
    fn eq(&self, other: &Self) -> bool {
        self.root() == other.root() || self.key() == other.key()
    }
}
impl Eq for StoredBinaryOperand {}
impl PartialOrd for StoredBinaryOperand {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredBinaryOperand {
    fn cmp(&self, other: &Self) -> Ordering {
        Self::compare_roots(self.root(), other.root())
    }
}
impl Hash for StoredBinaryOperand {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if let Some(leaf) = MachineOperandView::Shared(self.root()).written_leaf() {
            crate::kernel::execution_value::storage_keys::ScalarAtom::written(leaf).hash(state);
        } else {
            self.key().hash_word_operand(state);
        }
    }
}

impl KernelTerm {
    /// Retain the selected operands and the operator's own format even when
    /// the enclosing observation reads the result at a different width.
    pub(in crate::kernel) fn from_stored_binary(
        result: MachineIntegerType,
        format: MachineIntegerType,
        op: MachineBinaryOp,
        operands: [&StoredBinaryOperand; 2],
    ) -> Self {
        Self::machine_binary_shared_as(
            result,
            format,
            op,
            operands.map(|operand| operand.root().clone()),
        )
    }

    /// A written operator refers directly to each selected child producer.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(in crate::kernel) fn written_operator(&self) -> Option<OldMachineTerm> {
        let _conversion = crate::omt_census::enter_if(
            matches!(
                self.node(),
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
            ),
            "written_operator",
        );
        match self.node() {
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments: [a, b],
            } => Some(OldMachineTerm::RetainedBinary {
                format: *format,
                op: *operator,
                left: StoredBinaryOperand::new(a.clone()),
                right: StoredBinaryOperand::new(b.clone()),
            }),
            KernelTermNode::MachineUnary { .. } => Some(OldMachineTerm::RetainedUnary(
                StoredMachineUnary::from_root(self),
            )),
            _ => None,
        }
    }

    /// Normalize XOR in written order. Each distinct subtree receives the parity of
    /// its incoming occurrences before its children are visited.
    pub(in crate::kernel) fn checked_word32_xor(
        format: MachineIntegerType,
        left: Self,
        right: Self,
    ) -> Self {
        use std::collections::HashSet;
        if left == right {
            return Self::machine_word(format, 0);
        }
        let children = |node: &Self| match MachineOperandView::Shared(node).binary() {
            Some((
                ty,
                MachineBinaryOp::BitwiseXor,
                [MachineOperandView::Shared(a), MachineOperandView::Shared(b)],
            )) if ty == format => Some([a.clone(), b.clone()]),
            _ => None,
        };
        let mut seen = HashSet::new();
        let mut pending = vec![(right.clone(), false), (left.clone(), false)];
        let mut postorder = Vec::new();
        let mut atoms = Vec::new();
        while let Some((node, finish)) = pending.pop() {
            if finish {
                postorder.push(node);
            } else if seen.insert(node.id()) {
                crate::instrumentation::record_deterministic_work(1);
                if let Some([a, b]) = children(&node) {
                    pending.extend([(node, true), (b, false), (a, false)]);
                } else {
                    atoms.push(node);
                }
            }
        }

        let mut odd = HashSet::new();
        let toggle = |set: &mut HashSet<u64>, id| {
            if !set.insert(id) {
                set.remove(&id);
            }
        };
        toggle(&mut odd, left.id());
        toggle(&mut odd, right.id());
        for node in postorder.into_iter().rev() {
            if odd.remove(&node.id()) {
                for child in children(&node).expect("XOR children") {
                    toggle(&mut odd, child.id());
                }
            }
        }

        // Keep the first written producer of each odd atom, even if that specific
        // producer occurred an even number of times within a shared subtree.
        let cmp = |a: &Self, b: &Self| {
            crate::kernel::machine_operand_syntax_cmp(
                MachineOperandView::Shared(a),
                MachineOperandView::Shared(b),
            )
        };
        let mut bits = 0;
        atoms.retain(|atom| {
            if let Some(value) = MachineOperandView::Shared(atom).written_word32() {
                if odd.contains(&atom.id()) {
                    bits ^= value;
                }
                false
            } else {
                true
            }
        });
        atoms.sort_by(cmp);
        let mut result = Vec::new();
        for group in atoms.chunk_by(|a, b| cmp(a, b).is_eq()) {
            if group.iter().filter(|node| odd.contains(&node.id())).count() % 2 == 1 {
                result.push(group[0].clone());
            }
        }
        if bits != 0 {
            result.push(Self::machine_word(format, u128::from(bits)));
            result.sort_by(cmp);
        }
        result
            .into_iter()
            .reduce(|a, b| Self::machine_binary_shared(format, MachineBinaryOp::BitwiseXor, [a, b]))
            .unwrap_or_else(|| Self::machine_word(format, 0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;

    #[test]
    fn written_arithmetic_keeps_a_boolean_declaration_as_a_word_operand() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let name = Variable(1024928);
        let declaration = KernelTerm::variable(KernelType::Bool, name);
        let word = roots::int32_var(name);
        let unary = KernelTerm::machine_unary_shared(
            format,
            MachineUnaryOp::BitwiseNot,
            declaration.clone(),
        );
        let binary = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [declaration.clone(), declaration],
        );
        let native_unary =
            KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, word.clone())
                .written_operator()
                .unwrap();
        let native_binary = roots::binary(format, MachineBinaryOp::Add, word.clone(), word)
            .written_operator()
            .unwrap();
        for (root, written) in [(unary, native_unary), (binary, native_binary)] {
            let output = KernelTermExport::machine(&root).unwrap();
            let predicate = PredicateWord::from_view(MachineOperandView::Shared(&root)).unwrap();
            assert_eq!(
                predicate.cmp(&PredicateWord::Native(&written)),
                Ordering::Equal
            );
            let mut typed_hash = std::hash::DefaultHasher::new();
            let mut native_hash = std::hash::DefaultHasher::new();
            predicate.hash(&mut typed_hash);
            written.hash(&mut native_hash);
            assert_eq!(typed_hash.finish(), native_hash.finish());
            assert_eq!(output, written);
            assert_eq!(output.cmp(&written), Ordering::Equal);
            assert_eq!(
                root.scalar_storage_key(),
                ScalarStorageKey::native(&written)
            );
        }
    }

    #[test]
    fn cancelling_a_written_difference_reuses_the_surviving_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let base = roots::int32_variable(1024929);
        let selected = roots::int32_variable(1024930);
        let difference = roots::binary(
            format,
            MachineBinaryOp::Subtract,
            base.clone(),
            selected.clone(),
        )
        .written_operator()
        .unwrap();
        let OldMachineTerm::RetainedBinary { left, right, .. } = &difference else {
            unreachable!()
        };
        let exports = KernelTermExport::machine_export_count();
        let survivor = KernelTerm::machine_add_folded32(
            format,
            [
                MachineOperandView::Shared(&selected),
                MachineOperandView::Old(&difference),
            ],
        );
        assert_eq!(survivor, base);
        assert_eq!(&survivor, left.root());
        assert!(left.0.written.get().is_none() && right.0.written.get().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let sum = roots::binary(
            format,
            MachineBinaryOp::Add,
            base,
            roots::machine_literal(format, (1u128 << 100) | 3),
        )
        .written_operator()
        .unwrap();
        let OldMachineTerm::RetainedBinary { left, right, .. } = &sum else {
            unreachable!()
        };
        // Exact matching must reject the high bits. A low-word reader
        // deliberately truncates them and lends the original base.
        let view = MachineOperandView::Old(&sum);
        assert!(view.int32_add_const_base(3).is_none());
        assert!(left.0.written.get().is_none() && right.0.written.get().is_none());
        let (survivor, bits) = view.int32_add_const_parts().unwrap();
        assert_eq!(bits, 3);
        assert!(matches!(survivor, MachineOperandView::Shared(base) if base == left.root()));
        assert!(left.0.written.get().is_none() && right.0.written.get().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn a_written_operator_keeps_the_selected_read_beside_its_declaration() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let pointer = Address::symbolic(Variable(1_024_929));
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let name =
            crate::kernel::eval::load_variable_for_exact_cell(&point, &pointer, LoadKind::Int32, 4);
        let read =
            KernelTerm::scalar_read_descriptor(format, &point, &pointer, LoadKind::Int32).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let word = roots::binary(
            format,
            MachineBinaryOp::Subtract,
            roots::read_root(format, point, pointer, LoadKind::Int32),
            roots::int32_var(name),
        )
        .written_operator()
        .unwrap();
        let exact = KernelTermImport::for_exact_field_inputs().machine(format, &word);
        assert_eq!(exact.children()[0], read);
        assert!(matches!(exact.children()[1].node(), KernelTermNode::Variable(id) if *id == name));
        let numeric = KernelTermImport::default().machine(format, &word);
        assert_eq!(numeric.children()[0], read);
        let selected = crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap();
        assert_eq!(numeric.children()[1], selected);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_machine_leaf());
    }

    #[test]
    fn written_shift_projects_only_the_selected_operand_at_its_original_width() {
        let _session = crate::kernel::VerificationSession::enter();
        for (format, count_format) in [
            (MachineIntegerType::Int32, MachineIntegerType::UInt64),
            (MachineIntegerType::Int64, MachineIntegerType::UInt32),
        ] {
            let variable = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1024926),
            );
            let count = KernelTerm::machine_word(count_format, 5);
            let root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::ShiftRight,
                [variable.clone(), count.clone()],
            );
            let exports = KernelTermExport::machine_export_count();
            let word = KernelTermExport::machine(&root).unwrap();
            let OldMachineTerm::RetainedBinary { left, right, .. } = &word else {
                panic!("retained shift");
            };
            let (ty, op, [a, b]) = MachineOperandView::from(&word).binary().unwrap();
            assert_eq!((ty, op), (format, MachineBinaryOp::ShiftRight));
            assert!(matches!(a, MachineOperandView::Shared(child) if child == &variable));
            assert!(matches!(b, MachineOperandView::Shared(child) if child == &count));
            assert_eq!(b.binary_right_format(op, ty), count_format);
            assert_eq!(
                KernelTermImport::for_exact_field_inputs().machine(format, &word),
                root
            );
            assert!(left.0.written.get().is_none());
            assert!(right.0.written.get().is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports + 1);
            assert_eq!(
                right.written().written_literal_bits(),
                Some((count_format, 5))
            );
            assert!(left.0.written.get().is_none());

            let nonword = KernelTerm::integer_literal(5.into());
            let err = KernelTermExport::machine(&nonword).unwrap_err();
            let invalid = KernelTerm::machine_binary_shared(format, op, [variable, nonword]);
            assert_eq!(KernelTermExport::machine(&invalid).unwrap_err(), err);
        }
    }
}
