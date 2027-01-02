//! Checked written identity for the plain UInt64 operator payload.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use crate::kernel::primitives::kernel_term::StoredBinaryOperand;
use std::cmp::Ordering;
use std::collections::HashSet;
use std::hash::{Hash, Hasher};

#[derive(Clone)]
pub(in crate::kernel::primitives) struct RetainedArithmeticWord {
    root: KernelTerm,
    key: Key,
}

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
enum Key {
    // Order binary keys by operation, carrier and the two stored operands.
    // A unary key follows every binary key.
    Binary(
        MachineBinaryOp,
        MachineIntegerType,
        [StoredBinaryOperand; 2],
    ),
    Unary(ScalarStorageKey),
}

impl RetainedArithmeticWord {
    pub(in crate::kernel::primitives) fn from_root(root: KernelTerm) -> Result<Self, KernelTerm> {
        if !matches!(
            root.ty(),
            KernelType::Program(ProgramType::Int64 | ProgramType::UInt64)
        ) || !matches!(
            root.node(),
            KernelTermNode::MachineBinary { format, .. }
            | KernelTermNode::MachineUnary { format, .. } if format.bits() == 64
        ) {
            return Err(root);
        }
        Self::from_cast_source(root)
    }

    /// The exact operator spelling of a cast source is independent of the
    /// destination format. The written child keys still use the source
    /// operator's original format, operand order, and selected reads.
    pub(in crate::kernel::primitives) fn from_cast_source(
        root: KernelTerm,
    ) -> Result<Self, KernelTerm> {
        if !has_written_arithmetic_children(&root) {
            return Err(root);
        }
        Self::from_checked_operator(root)
    }

    /// A projected address may spell a registered name plus a literal byte
    /// displacement. Preserve the declared name and the original operand order.
    pub(super) fn from_numeric_address_addition(root: KernelTerm) -> Result<Self, KernelTerm> {
        let KernelTermNode::MachineBinary {
            format: MachineIntegerType::UInt64,
            operator: MachineBinaryOp::Add,
            arguments: [left, right],
        } = root.node()
        else {
            return Err(root);
        };
        let registered = |root: &KernelTerm| {
            matches!(
                MachineOperandView::Shared(root).written_leaf(),
                Some(WrittenMachineLeaf::Variable(name)) if crate::kernel::is_load_variable(&name)
            )
        };
        if !(registered(left) && literal(right).is_some()
            || literal(left).is_some() && registered(right))
        {
            return Err(root);
        }
        Self::from_checked_operator(root)
    }

    fn from_checked_operator(root: KernelTerm) -> Result<Self, KernelTerm> {
        let key = match root.node() {
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            } => Key::Binary(
                *operator,
                *format,
                arguments.clone().map(StoredBinaryOperand::new),
            ),
            KernelTermNode::MachineUnary { .. } => Key::Unary(root.scalar_storage_key()),
            _ => return Err(root),
        };
        Ok(Self { root, key })
    }

    pub(super) fn root(&self) -> &KernelTerm {
        &self.root
    }

    pub(super) fn into_root(self) -> KernelTerm {
        self.root
    }

    pub(in crate::kernel::primitives) fn rank(&self) -> isize {
        match self.key {
            Key::Binary(..) => 2,
            Key::Unary(_) => 3,
        }
    }
}

/// Inspect typed children before using the existing written storage readers.
/// Those readers have compatibility behavior for other shapes. In particular,
/// a read without an existing Load must not enter their interning fallback.
pub(super) fn has_written_arithmetic_children(root: &KernelTerm) -> bool {
    let mut seen = HashSet::new();
    has_written_arithmetic_children_in(root, &mut seen)
}

pub(super) fn has_written_arithmetic_children_in(
    root: &KernelTerm,
    seen: &mut HashSet<u64>,
) -> bool {
    let mut pending = vec![root];
    while let Some(root) = pending.pop() {
        if !seen.insert(root.id()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        match root.node() {
            KernelTermNode::MachineBinary { arguments, .. } => pending.extend(arguments),
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => pending.push(operand),
            KernelTermNode::If {
                arguments: [condition, yes, no],
            } => {
                if !RetainedWord64::<false>::accepts_boolean_guard_in(condition, seen) {
                    return false;
                }
                pending.extend([yes, no]);
            }
            KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_)
            | KernelTermNode::ApplicationCount(_)
            | KernelTermNode::IntegerToMachine { .. } => {}
            KernelTermNode::BoolCast { operand, .. }
                if RetainedWord64::<false>::accepts_boolean_guard_in(operand, seen) => {}
            KernelTermNode::IntegerAddress { address, .. } if address.written().is_ok() => {}
            // An observation leaf has its producer's written key. A rewrite
            // by an Integer equality can place one inside a machine word.
            KernelTermNode::MachineObservationInput { observation, .. } => {
                pending.push(observation.written_producer());
            }
            KernelTermNode::Variable(variable)
                if root.is_machine_variable() && !crate::kernel::is_load_variable(variable) => {}
            // An owned UInt64 read interned as its typed descriptor.
            KernelTermNode::MemoryLoad { .. } if root.owned_integer_read().is_some() => {}
            node if node.exact_written_call_key().is_some() => {}
            KernelTermNode::Call { .. } | KernelTermNode::FloatConvert { .. }
                if root.exact_written_scalar_atom().is_some() => {}
            node => match node.written_word_slot() {
                Some(WrittenWordSlot::Read(read, _))
                    if matches!(
                        root.ty(),
                        KernelType::Program(ProgramType::Int128 | ProgramType::UInt128)
                    ) && !read.is_registered() =>
                {
                    return false;
                }
                Some(
                    WrittenWordSlot::Leaf(..)
                    | WrittenWordSlot::Read(..)
                    | WrittenWordSlot::Address(..)
                    | WrittenWordSlot::IntegerConversion(..),
                ) => {}
                Some(WrittenWordSlot::MixedCall(_))
                    if root.exact_written_scalar_atom().is_some() => {}
                Some(WrittenWordSlot::Produced(producer)) => {
                    if let Some(child) = producer.root() {
                        pending.push(child);
                    } else if producer.owned_written_read_key().is_none() {
                        return false;
                    }
                }
                _ => return false,
            },
        }
    }
    true
}

impl std::fmt::Debug for RetainedArithmeticWord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RetainedArithmeticWord")
            .field("root", &self.root.id())
            .finish()
    }
}

impl PartialEq for RetainedArithmeticWord {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}

impl Eq for RetainedArithmeticWord {}

impl PartialOrd for RetainedArithmeticWord {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RetainedArithmeticWord {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key.cmp(&other.key)
    }
}

impl Hash for RetainedArithmeticWord {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.rank().hash(state);
        match &self.key {
            Key::Binary(op, format, [left, right]) => {
                op.hash(state);
                format.hash(state);
                left.hash(state);
                right.hash(state);
            }
            Key::Unary(key) => key.hash(state),
        }
    }
}

pub(super) fn constant(root: &KernelTerm) -> Option<u64> {
    super::super::term_operations::written_uint64_constant(MachineOperandView::Shared(root))
}

fn literal(root: &KernelTerm) -> Option<u64> {
    match MachineOperandView::Shared(root).written_literal_bits() {
        Some((MachineIntegerType::UInt64, bits)) => Some(bits as u64),
        _ => None,
    }
}

fn children(op: MachineBinaryOp, root: &KernelTerm) -> Option<&[KernelTerm; 2]> {
    match root.node() {
        KernelTermNode::MachineBinary {
            operator,
            format: MachineIntegerType::UInt64,
            arguments,
        } if *operator == op => Some(arguments),
        _ => None,
    }
}

fn symbolic_and_constant([left, right]: &[KernelTerm; 2]) -> Option<(&KernelTerm, u64)> {
    match (constant(left), constant(right)) {
        (None, Some(bits)) => Some((left, bits)),
        (Some(bits), None) => Some((right, bits)),
        _ => None,
    }
}

/// Specification arithmetic only computes a pair of written literals.
pub(super) fn logical_binary(
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let literal = |root: &KernelTerm| {
        matches!(
            MachineOperandView::Shared(root).written_literal_bits(),
            Some((
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64,
                _
            ))
        )
    };
    if literal(&left) && literal(&right) {
        binary(op, left, right)
    } else {
        KernelTerm::machine_binary_shared(MachineIntegerType::UInt64, op, [left, right])
    }
}

impl KernelTerm {
    /// Build a total unsigned operation on already converted operands. Use
    /// the same reductions as program evaluation so a generated identity
    /// retains the exact word that its certificate will denote.
    pub fn uint64_total_binary(op: MachineBinaryOp, [left, right]: [Self; 2]) -> Option<Self> {
        use MachineBinaryOp as Op;
        if !matches!(
            op,
            Op::Add | Op::Subtract | Op::Multiply | Op::BitwiseAnd | Op::BitwiseOr
        ) || left.ty() != &KernelType::Program(ProgramType::UInt64)
            || right.ty() != &KernelType::Program(ProgramType::UInt64)
        {
            return None;
        }
        Some(binary(op, left, right))
    }
}

/// The written UInt64 reductions operate on typed producers. The caller
/// supplies the existing execution guards for division and shifting.
pub(super) fn binary(op: MachineBinaryOp, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    use MachineBinaryOp as Op;
    let format = MachineIntegerType::UInt64;
    let word = |bits: u64| KernelTerm::machine_word(format, bits.into());
    let a = constant(&left);
    let b = if op.is_shift() {
        MachineOperandView::Shared(&right)
            .written_literal()
            .and_then(|count| count.shift_count())
            .map(u64::from)
    } else {
        constant(&right)
    };

    match op {
        Op::Add | Op::Subtract => {
            if op == Op::Add && literal(&left) == Some(0) {
                return right;
            }
            if literal(&right) == Some(0) {
                return left;
            }
            let inverse = if op == Op::Add { Op::Subtract } else { Op::Add };
            if let Some([inner, amount]) = children(inverse, &left)
                && let Some(taken) = literal(&right)
                && literal(amount) == Some(taken)
            {
                return inner.clone();
            }
            if op == Op::Subtract
                && left.is_machine_variable()
                && right.is_machine_variable()
                && MachineOperandView::Shared(&left).variable()
                    == MachineOperandView::Shared(&right).variable()
            {
                return word(0);
            }
        }
        Op::Multiply => match (a, b) {
            (_, Some(1)) => return left,
            (Some(1), _) => return right,
            (_, Some(0)) | (Some(0), _) => return word(0),
            _ => {}
        },
        Op::BitwiseAnd => {
            if let Some(mask) = b
                && let Some((value, bits)) = children(op, &left).and_then(symbolic_and_constant)
            {
                return binary(op, value.clone(), word(bits & mask));
            }
            if a == Some(0) || b == Some(0) {
                return word(0);
            }
            if let Some(mask) = b
                && let Some((value, bits)) =
                    children(Op::BitwiseOr, &left).and_then(symbolic_and_constant)
            {
                return binary(
                    Op::BitwiseOr,
                    binary(op, value.clone(), word(mask)),
                    word(bits & mask),
                );
            }
        }
        Op::BitwiseOr => {
            if let Some(bits) = b
                && let Some([left, right]) = children(Op::BitwiseAnd, &left)
                && let Some(mask) = constant(left).or_else(|| constant(right))
                && mask & !bits == 0
            {
                return word(bits);
            }
            if a == Some(0) {
                return right;
            }
            if b == Some(0) {
                return left;
            }
        }
        _ => {}
    }
    if let (Some(a), Some(b)) = (a, b) {
        if let Some(bits) = op.evaluate_uint64(a, b) {
            return word(bits);
        }
        if !op.is_shift() {
            return KernelTerm::machine_binary_shared(format, op, [word(a), word(b)]);
        }
    }
    KernelTerm::machine_binary_shared(format, op, [left, right])
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::VerificationSession;

    use crate::kernel::test_terms::{HashWrites, hash_writes};

    const FORMAT: MachineIntegerType = MachineIntegerType::UInt64;
    const OPS: [MachineBinaryOp; 10] = [
        MachineBinaryOp::Add,
        MachineBinaryOp::Subtract,
        MachineBinaryOp::Multiply,
        MachineBinaryOp::Divide,
        MachineBinaryOp::Remainder,
        MachineBinaryOp::ShiftLeft,
        MachineBinaryOp::ShiftRight,
        MachineBinaryOp::BitwiseAnd,
        MachineBinaryOp::BitwiseOr,
        MachineBinaryOp::BitwiseXor,
    ];

    fn variable(id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(id))
    }

    #[test]
    fn retained_operator_keys_preserve_ordered_children_and_carriers() {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let address = Address::symbolic(Variable(998_451));
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let read = |point| {
            KernelTerm::from_owned_machine_read(
                FORMAT,
                WrittenMachineRead::named(point, address.clone().into(), kind),
            )
        };
        let exact = read(point.clone().for_exact_read());
        let indexed = read(point.for_indexed_cell_read());
        let rhs = KernelTerm::machine_word(MachineIntegerType::Int32, 17);
        let mut cases = Vec::new();
        for operator in OPS {
            for first in [exact.clone(), indexed.clone()] {
                cases.push(KernelTerm::machine_binary_shared(
                    FORMAT,
                    operator,
                    [first.clone(), rhs.clone()],
                ));
                cases.push(KernelTerm::machine_binary_shared(
                    FORMAT,
                    operator,
                    [rhs.clone(), first],
                ));
            }
        }
        for first in [exact.clone(), indexed.clone()] {
            let divide = KernelTerm::machine_binary_shared_as(
                FORMAT,
                MachineIntegerType::Int64,
                MachineBinaryOp::Divide,
                [
                    first,
                    KernelTerm::machine_word(MachineIntegerType::Int64, 7),
                ],
            );
            cases.push(divide.clone());
            cases.push(KernelTerm::machine_unary_shared(
                FORMAT,
                MachineUnaryOp::BitwiseNot,
                divide,
            ));
        }
        // A literal sorts before a read. The read selection itself has no
        // effect on the key. Both complements have the same numeric operand.
        #[derive(PartialEq, Eq, PartialOrd, Ord)]
        enum Expected {
            Binary(MachineBinaryOp, MachineIntegerType, bool),
            Complement,
        }
        let exports = KernelTermExport::machine_export_count();
        let expected = cases
            .iter()
            .map(|root| {
                let mut writes = HashWrites::default();
                root.scalar_storage_key().hash_stored_word(&mut writes);
                let order = match root.node() {
                    KernelTermNode::MachineBinary {
                        operator,
                        format,
                        arguments,
                    } => {
                        let read_first = MachineOperandView::Shared(&arguments[0])
                            .written_read_parts()
                            .is_some();
                        Expected::Binary(*operator, *format, read_first)
                    }
                    KernelTermNode::MachineUnary {
                        operator: MachineUnaryOp::BitwiseNot,
                        ..
                    } => Expected::Complement,
                    _ => panic!("retained operator"),
                };
                (order, writes.0)
            })
            .collect::<Vec<_>>();
        let retained = cases
            .iter()
            .map(|root| RetainedUInt64::from_written_operator(root.clone()).unwrap())
            .collect::<Vec<_>>();
        for (i, left) in retained.iter().enumerate() {
            assert_eq!(hash_writes(left), expected[i].1);
            for (j, right) in retained.iter().enumerate() {
                assert_eq!(left == right, expected[i].0 == expected[j].0);
                assert_eq!(left.cmp(right), expected[i].0.cmp(&expected[j].0));
            }
            assert!(left.clone().into_operator_root().id() == cases[i].id());
        }
        assert_eq!(retained[0], retained[2]);
        let [written_exact, written_indexed] =
            [&retained[0], &retained[2]].map(|word| word.clone().into_operator_root());
        let [select_exact, select_indexed] = [&written_exact, &written_indexed].map(|root| {
            let (_, _, [left, _]) = MachineOperandView::Shared(root).binary().unwrap();
            left.written_read_parts().unwrap().0.is_exact_read()
        });
        assert!(select_exact);
        assert!(!select_indexed);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_operator_admission_refuses_unowned_reads_and_preserves_numeric_addresses() {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_indexed_cell_read();
        let cell = Address::symbolic(Variable(998_452));
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let unowned = KernelMemoryRead::at(point.clone(), &cell).scalar_operand(FORMAT, kind);
        let address = KernelTerm::integer_pointer_word(&cell);
        let operation =
            |root| KernelTerm::machine_unary_shared(FORMAT, MachineUnaryOp::BitwiseNot, root);
        let exports = KernelTermExport::machine_export_count();
        assert!(RetainedUInt64::from_written_operator(operation(unowned.clone())).is_err());
        let numeric = RetainedUInt64::from_written_operator(operation(address))
            .expect("a written numeric address has no complete pointer metadata");
        let (_, _, operand) = MachineOperandView::Shared(numeric.operand_root())
            .unary()
            .expect("written complement");
        assert_eq!(operand.integer_address(), Some(cell.shared()));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        // Caching a descriptor interns its load without acquiring a read site.
        let read = unowned.cache_descriptor_read().unwrap();
        assert_eq!(read.written_read_parts(), (&point, &cell, kind));
        assert!(read.point().written_read_key() == point.written_read_key());
        assert!(RetainedUInt64::from_written_operator(operation(unowned)).is_err());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_operators_read_an_observation_leaf_through_its_producer() {
        let _session = VerificationSession::enter();
        let observe = |root: &KernelTerm| {
            let observation = SharedMachineIntegerTerm::from_retained_input(FORMAT, root).unwrap();
            KernelTerm::machine_observation_leaf(FORMAT, observation)
        };
        let word = |id| KernelTerm::integer_pointer_word(&Address::symbolic(Variable(id)));
        let distance = |left, right| {
            RetainedUInt64::from_written_operator(KernelTerm::machine_binary_shared(
                FORMAT,
                MachineBinaryOp::Subtract,
                [left, right],
            ))
        };
        let [p, q] = [word(998_453), word(998_454)];
        let written = distance(q.clone(), p.clone()).unwrap();
        let observed = distance(observe(&q), observe(&p)).unwrap();
        assert_eq!(observed, written);
        assert_eq!(hash_writes(&observed), hash_writes(&written));
        assert_ne!(distance(observe(&p), observe(&q)).unwrap(), written);

        // A leaf over a read with no registered load is refused like the read.
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_indexed_cell_read();
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let unowned = KernelMemoryRead::at(point, &Address::symbolic(Variable(998_455)))
            .scalar_operand(FORMAT, kind);
        assert!(distance(observe(&unowned), p.clone()).is_err());
        assert!(distance(unowned, p).is_err());
    }

    fn literal_result(op: MachineBinaryOp, a: u64, b: u64) -> Option<u64> {
        use MachineBinaryOp::*;
        match op {
            Add => Some(a.wrapping_add(b)),
            Subtract => Some(a.wrapping_sub(b)),
            Multiply => Some(a.wrapping_mul(b)),
            Divide => a.checked_div(b),
            Remainder => a.checked_rem(b),
            ShiftLeft => a.checked_shl(b.try_into().ok()?),
            ShiftRight => a.checked_shr(b.try_into().ok()?),
            BitwiseAnd => Some(a & b),
            BitwiseOr => Some(a | b),
            BitwiseXor => Some(a ^ b),
        }
    }

    #[test]
    fn retained_operator_logical_results_keep_symbolic_spelling() {
        let _session = VerificationSession::enter();
        let x = variable(998_454);
        let word = |bits: u64| KernelTerm::machine_word(FORMAT, bits.into());
        let exports = KernelTermExport::machine_export_count();
        for op in OPS {
            for bits in [0, 1, 64] {
                for left in [x.clone(), word(13)] {
                    let expected = if left == x {
                        None
                    } else {
                        literal_result(op, 13, bits)
                    }
                    .map(word)
                    .unwrap_or_else(|| {
                        KernelTerm::machine_binary_shared(FORMAT, op, [left.clone(), word(bits)])
                    });
                    let result = RetainedUInt64::from_operator_result(left)
                        .unwrap()
                        .operator_logical_binary(op, word(bits))
                        .unwrap()
                        .into_operator_root();
                    assert_eq!(result, expected, "{op:?} {bits}");
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_operator_results_keep_reductions_and_invalid_literals() {
        use MachineBinaryOp::*;
        let _session = VerificationSession::enter();
        let x = variable(998_453);
        let word = |bits: u64| KernelTerm::machine_word(FORMAT, bits.into());
        let exports = KernelTermExport::machine_export_count();
        for op in OPS {
            let run = |left, right| {
                RetainedUInt64::from_operator_result(left)
                    .unwrap()
                    .operator_binary(op, right)
                    .unwrap()
                    .into_operator_root()
            };
            let raw = |a, b| KernelTerm::machine_binary_shared(FORMAT, op, [a, b]);
            let expected = match op {
                Add | Subtract | BitwiseOr => x.clone(),
                Multiply | BitwiseAnd => word(0),
                _ => raw(x.clone(), word(0)),
            };
            assert_eq!(run(x.clone(), word(0)), expected);
            for bits in [0, 64, 7] {
                let expected = literal_result(op, 54, bits)
                    .map(word)
                    .unwrap_or_else(|| raw(word(54), word(bits)));
                assert_eq!(run(word(54), word(bits)), expected, "{op:?} {bits}");
            }
            let count = KernelTerm::machine_word(MachineIntegerType::Int32, 3);
            assert_eq!(run(x.clone(), count.clone()), raw(x.clone(), count));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let expected =
            KernelTerm::machine_unary_shared(FORMAT, MachineUnaryOp::BitwiseNot, x.clone());
        let exports = KernelTermExport::machine_export_count();
        let complement = RetainedUInt64::from_operator_result(x)
            .unwrap()
            .operator_complement()
            .unwrap()
            .into_operator_root();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(complement, expected);
    }
}
