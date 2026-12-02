//! Exact typed unary syntax retained by machine-valued fields.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

/// Arithmetic over declarations and literal bits needs no producer-specific output.
/// A cast preserves that property, but is outside the leaf-only predicate grammar.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WrittenArithmetic {
    Leaves,
    Cast,
    Source,
}

impl WrittenArithmetic {
    pub(super) fn for_node(node: &KernelTermNode) -> Self {
        match node {
            KernelTermNode::Variable(_)
            | KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_) => Self::Leaves,
            KernelTermNode::MachineBinary {
                arguments: [left, right],
                ..
            } => left
                .0
                .key
                .0
                .written_arithmetic
                .max(right.0.key.0.written_arithmetic),
            KernelTermNode::MachineUnary { operand, .. } => operand.0.key.0.written_arithmetic,
            KernelTermNode::MachineCast { operand, .. } => {
                Self::Cast.max(operand.0.key.0.written_arithmetic)
            }
            other => match other.written_word_slot() {
                Some(
                    WrittenWordSlot::Variable(..)
                    | WrittenWordSlot::SharedLeaf(..)
                    | WrittenWordSlot::Binary(..),
                ) => Self::Leaves,
                Some(WrittenWordSlot::Compound(word)) if word.is_leaf_arithmetic() => Self::Leaves,
                Some(WrittenWordSlot::Compound(word)) if !word.has_written_source() => Self::Cast,
                _ => Self::Source,
            },
        }
    }
}

impl KernelTerm {
    pub(in crate::kernel) fn retains_written_arithmetic_source(&self) -> bool {
        matches!(
            self.node(),
            KernelTermNode::MachineUnary { .. } | KernelTermNode::MachineBinary { .. }
        ) && self.0.key.0.written_arithmetic == WrittenArithmetic::Source
    }
}

/// A node key retains the typed child without making a root own its cached output.
#[derive(Clone)]
pub struct StoredMachineUnary(Arc<UnaryData>);

struct UnaryData {
    key: NodeKey,
    written_child: OnceLock<OldMachineTerm>,
    storage_key: OnceLock<ScalarStorageKey>,
}

impl StoredMachineUnary {
    pub(in crate::kernel) fn from_root(root: &KernelTerm) -> Self {
        debug_assert!(matches!(root.node(), KernelTermNode::MachineUnary { .. }));
        Self(Arc::new(UnaryData {
            key: root.0.key.clone(),
            written_child: OnceLock::new(),
            storage_key: OnceLock::new(),
        }))
    }

    pub(super) fn checked_output(root: &KernelTerm) -> Result<Self, &'static str> {
        if root.0.key.0.known_machine_output {
            return Ok(Self::from_root(root));
        }
        let mut pending = vec![root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            if node.0.key.0.known_machine_output || !visited.insert(node.id()) {
                continue;
            }
            match node.node() {
                KernelTermNode::MachineBinary { arguments, .. } => {
                    pending.extend(arguments.iter().rev())
                }
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => pending.push(operand),
                _ => {
                    KernelTermExport::machine(node)?;
                }
            }
        }
        Ok(Self::from_root(root))
    }

    pub(super) fn written_syntax(&self) -> (bool, bool) {
        let syntax = self.0.key.0.written_arithmetic;
        (
            syntax == WrittenArithmetic::Leaves,
            syntax == WrittenArithmetic::Source,
        )
    }

    pub(in crate::kernel) fn storage_key(&self) -> &ScalarStorageKey {
        self.0.storage_key.get_or_init(|| {
            let (format, op, child) = self.parts();
            ScalarStorageKey::word_unary(format, op, child)
        })
    }

    pub(in crate::kernel) fn root(&self) -> KernelTerm {
        KernelTerm::from_node_key(self.0.key.clone())
    }

    pub(crate) fn parts(&self) -> (MachineIntegerType, MachineUnaryOp, &KernelTerm) {
        let KernelTermNode::MachineUnary {
            format,
            operator,
            operand,
        } = &self.0.key.0.node
        else {
            unreachable!("typed unary producer");
        };
        (*format, *operator, operand)
    }

    pub(crate) fn written_child(&self) -> &OldMachineTerm {
        self.0.written_child.get_or_init(|| {
            KernelTermExport::machine(self.parts().2).expect("written unary operand")
        })
    }
}

impl std::fmt::Debug for StoredMachineUnary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (format, op, _) = self.parts();
        f.debug_struct("Unary")
            .field("format", &format)
            .field("op", &op)
            .field("operand", self.written_child())
            .finish()
    }
}
impl PartialEq for StoredMachineUnary {
    fn eq(&self, other: &Self) -> bool {
        self.storage_key() == other.storage_key()
    }
}
impl Eq for StoredMachineUnary {}
impl PartialOrd for StoredMachineUnary {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredMachineUnary {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.storage_key().cmp(other.storage_key())
    }
}
impl std::hash::Hash for StoredMachineUnary {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.storage_key().hash(state);
    }
}

impl KernelTermImport {
    /// Reinterpret a retained written operator for a numeric or partial arithmetic import.
    /// An old variable's declaration may resolve to a selected load only in this import.
    pub(super) fn import_written_operator(
        &mut self,
        root: &KernelTerm,
        result: MachineIntegerType,
        arithmetic_only: bool,
    ) -> Option<KernelTerm> {
        use std::collections::HashMap;
        type Key = (u64, MachineIntegerType);
        let mut memo: HashMap<Key, KernelTerm> = HashMap::new();
        let mut stack = vec![(root, result, false)];
        while let Some((node, result, ready)) = stack.pop() {
            let key = (node.id(), result);
            if memo.contains_key(&key) {
                continue;
            }
            let projected = match node.node() {
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => {
                    if !ready {
                        stack.push((node, result, true));
                        stack.push((operand, *format, false));
                        continue;
                    }
                    let child = &memo[&(operand.id(), *format)];
                    if child == operand {
                        node.with_machine_observation_type(result)
                    } else {
                        KernelTerm::machine_unary_shared(*format, *operator, child.clone())
                            .with_machine_observation_type(result)
                    }
                }
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments: [left, right],
                } => {
                    let right_format =
                        MachineOperandView::Shared(right).binary_right_format(*operator, *format);
                    if !ready {
                        stack.push((node, result, true));
                        stack.push((right, right_format, false));
                        stack.push((left, *format, false));
                        continue;
                    }
                    let a = &memo[&(left.id(), *format)];
                    let b = &memo[&(right.id(), right_format)];
                    if a == left && b == right {
                        node.with_machine_observation_type(result)
                    } else {
                        KernelTerm::machine_binary_shared_as(
                            result,
                            *format,
                            *operator,
                            [a.clone(), b.clone()],
                        )
                    }
                }
                KernelTermNode::MachineLiteral(_) | KernelTermNode::ThreadHandle(_) => {
                    node.with_machine_observation_type(result)
                }
                KernelTermNode::Variable(name) if !crate::kernel::eval::is_load_variable(name) => {
                    node.with_machine_observation_type(result)
                }
                _ => {
                    let output;
                    let word = if let Some(input) = node.retained_machine_input() {
                        input
                    } else {
                        output = KernelTermExport::machine(node).ok()?;
                        &output
                    };
                    if arithmetic_only {
                        self.machine_arithmetic(result, word)?
                    } else {
                        self.machine(result, word)
                    }
                }
            };
            memo.insert(key, projected);
        }
        memo.remove(&(root.id(), result))
    }
}

impl KernelTerm {
    /// Move the written binary and unary operands into typed nodes. Other families retain
    /// their exact written field, including any selected read or unsized argument slot.
    pub(in crate::kernel) fn written_operator_operand(
        result: MachineIntegerType,
        word: OldMachineTerm,
    ) -> Self {
        enum Frame {
            Visit(MachineIntegerType, OldMachineTerm),
            Build(MachineIntegerType, MachineIntegerType, MachineBinaryOp),
        }
        let mut pending = vec![Frame::Visit(result, word)];
        let mut values = Vec::new();
        while let Some(frame) = pending.pop() {
            match frame {
                Frame::Visit(
                    result,
                    OldMachineTerm::Binary {
                        format,
                        op,
                        left,
                        right,
                    },
                ) => {
                    let right_format =
                        MachineOperandView::from(right.as_ref()).binary_right_format(op, format);
                    pending.push(Frame::Build(result, format, op));
                    pending.push(Frame::Visit(right_format, *right));
                    pending.push(Frame::Visit(format, *left));
                }
                Frame::Visit(result, OldMachineTerm::RetainedUnary(unary)) => {
                    values.push(unary.root().with_machine_observation_type(result));
                }
                Frame::Visit(result, leaf) => {
                    values.push(Self::owned_written_machine_operand(result, leaf))
                }
                Frame::Build(result, format, op) => {
                    let right = values.pop().expect("right binary operand");
                    let left = values.pop().expect("left binary operand");
                    values.push(Self::machine_binary_shared_as(
                        result,
                        format,
                        op,
                        [left, right],
                    ));
                }
            }
        }
        values.pop().expect("written operand")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unary_native_output_retains_a_shared_prefix_and_refuses_a_nonword_child() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut child = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(1024921),
        );
        for _ in 0..64 {
            child = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [child.clone(), child],
            );
        }
        let root =
            KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, child.clone());
        let before = KernelTermExport::machine_export_count();
        let output = KernelTermExport::machine(&root).unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), before + 1);
        let OldMachineTerm::RetainedUnary(unary) = &output else {
            panic!("retained complement");
        };
        assert_eq!(unary.parts().2, &child);
        assert!(MachineOperandView::Old(&output).cast().is_none());
        assert!(unary.0.written_child.get().is_none());
        assert_eq!(
            KernelTermImport::for_exact_field_inputs().machine(format, &output),
            root
        );
        assert!(unary.0.written_child.get().is_none());
        let invalid = KernelTerm::integer_literal(12.into());
        let expected = KernelTermExport::machine(&invalid).unwrap_err();
        let root = KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, invalid);
        assert_eq!(KernelTermExport::machine(&root).unwrap_err(), expected);
    }

    #[test]
    fn complement_reads_low_bits_and_preserves_the_entire_written_literal() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = (1u128 << 110) | 0x9abc;
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let literal = OldMachineTerm::literal_word(format, bits);
            let complement =
                OldMachineTerm::written_unary(format, MachineUnaryOp::BitwiseNot, literal);
            let OldMachineTerm::RetainedUnary(unary) = &complement else {
                panic!("retained complement")
            };
            let view = MachineOperandView::Shared(unary.parts().2);
            assert_eq!(view.written_literal_bits(), Some((format, bits)));
            assert!(view.written_literal().is_none());
            if format.format().bits() == 32 {
                assert_eq!(complement.as_const(), Some(!(bits as u32)));
            } else {
                assert_eq!(complement.bitvector64_as_const(), Some(!(bits as u64)));
            }
            assert!(unary.0.written_child.get().is_none());
            assert_eq!(
                unary.written_child().written_literal_bits(),
                Some((format, bits))
            );
        }
    }

    #[test]
    fn retained_complement_separates_a_written_name_from_its_registered_numeric_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1024922));
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let name = crate::kernel::eval::load_variable_for_cell_with_origin(
            &point,
            &cell,
            LoadKind::Int32,
            4,
            &point,
        );
        let format = MachineIntegerType::Int32;
        let word = OldMachineTerm::written_unary(
            format,
            MachineUnaryOp::BitwiseNot,
            OldMachineTerm::var(name),
        );
        let numeric = KernelTermImport::default().machine(format, &word);
        let written = KernelTermImport::for_exact_field_inputs().machine(format, &word);
        assert!(matches!(
            numeric.children()[0].node(),
            KernelTermNode::MemoryLoad { .. }
        ));
        assert!(
            matches!(written.children()[0].node(), KernelTermNode::Variable(id) if *id == name)
        );
        let OldMachineTerm::RetainedUnary(unary) = &word else {
            panic!("retained complement");
        };
        assert!(unary.0.written_child.get().is_none());
        assert_eq!(unary.written_child().written_variable(), Some(&name));
    }
}
