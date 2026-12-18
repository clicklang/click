//! A floating value preserves its representation. IEEE comparison is a
//! predicate on two such values, including when both refer to the same
//! class. In particular, the two zeros may compare equal and NaN may fail
//! a comparison with itself.
use super::*;
use crate::kernel::{FloatBinaryOperator, FloatClassification, KernelTerm, KernelTermNode as K};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::kernel::equality_graph::terms) enum FloatHead {
    Bits(KernelFloatType, u64),
    Variable(KernelFloatType, Variable),
    Input(KernelFloatType, u64),
    Read(KernelFloatType, ReadKey),
    Negate(KernelFloatType),
    Binary(KernelFloatType, FloatBinaryOperator),
    Convert(ProgramType, ProgramType),
    Classify(KernelFloatType, FloatClassification),
}

impl TermClasses {
    pub(in crate::kernel::equality_graph::terms) fn intern_float(
        &mut self,
        root: &KernelTerm,
    ) -> u64 {
        self.intern_expression(Work::Float(root))
    }

    pub(super) fn register_float<'a>(
        &mut self,
        root: &'a KernelTerm,
        pending: &mut Vec<Work<'a>>,
        values: &mut Vec<u64>,
    ) {
        if let Some((_, node)) = self.shared_float_classes.get(&root.id()) {
            values.push(*node);
            return;
        }
        pending.push(Work::RememberFloat(root));
        let view = FloatOperandView::Shared(root);
        let format = view.format();
        let input = view.producer();
        let FloatOperandView::Shared(producer) = input;
        if let Some(bits) = view.literal_bits() {
            values.push(self.intern_node(Node::Float(FloatHead::Bits(format, bits))));
            return;
        }
        if let Some(name) = view.variable() {
            values.push(self.intern_node(Node::Float(FloatHead::Variable(format, name))));
            return;
        }
        match producer.node() {
            K::FloatNegate { operand } => {
                let head = self.intern_node(Node::Float(FloatHead::Negate(format)));
                pending.push(Work::Call(head, 1));
                pending.push(Work::Float(operand));
            }
            K::FloatBinary {
                operator,
                arguments: [left, right],
            } => {
                let head = self.intern_node(Node::Float(FloatHead::Binary(format, *operator)));
                pending.push(Work::Call(head, 2));
                pending.push(Work::Float(right));
                pending.push(Work::Float(left));
            }
            K::FloatConvert {
                source,
                destination,
                operand,
            } => {
                let head = self.intern_node(Node::Float(FloatHead::Convert(*source, *destination)));
                pending.push(Work::Call(head, 1));
                if let Some(ty) = MachineIntegerType::from_program_type(*source) {
                    pending.push(Work::CommonMachine(operand, W::native(ty)));
                } else {
                    pending.push(Work::Float(operand));
                }
            }
            K::If {
                arguments: [guard, yes, no],
            } => {
                let head = self.choice_head(ResultSort::Float(format), guard);
                pending.push(Work::Call(head, 2));
                pending.push(Work::Float(no));
                pending.push(Work::Float(yes));
            }
            K::FloatCall(call) => pending.push(Work::Application(
                CallInput::Retained(&call.name, &call.arguments, &call.shared_machine_arguments),
                ResultSort::Float(format),
            )),
            K::FloatRead(read) => {
                let (point, address) = read.parts();
                let head = self.intern_node(Node::Float(FloatHead::Read(
                    format,
                    point.congruence_read_key(),
                )));
                let address = self.numeric_address(&address.export().expect("float read address"));
                values.push(self.intern_node(Node::Apply(head, address)));
            }
            _ => {
                // Retain exact source identities for foreign scalar inputs.
                // The memo owns the producer for the lifetime of this key.
                values.push(self.intern_node(Node::Float(FloatHead::Input(format, producer.id()))));
            }
        }
    }

    pub(super) fn float_predicate_node(&mut self, root: &KernelTerm) -> u64 {
        let (kind, [a, b]) = match root.node() {
            K::FloatIdentity { format, arguments } => {
                (ConditionKind::FloatIdentity(*format), arguments)
            }
            K::FloatCompare {
                format,
                operator,
                arguments,
            } => (ConditionKind::FloatCompare(*format, *operator), arguments),
            K::FloatClassify {
                format,
                classification,
                operand,
            } => {
                let head =
                    self.intern_node(Node::Float(FloatHead::Classify(*format, *classification)));
                let value = self.intern_float(operand);
                return self.intern_node(Node::Apply(head, value));
            }
            _ => unreachable!("float predicate"),
        };
        let left = self.intern_float(a);
        let right = self.intern_float(b);
        self.intern_node(Node::Condition(kind, left, right))
    }

    pub(in crate::kernel::equality_graph) fn admit_float_predicate(
        &mut self,
        root: &KernelTerm,
        value: bool,
    ) {
        let node = self.float_predicate_node(root);
        let kind = match self.applications.get(&node).copied() {
            Some(Application::Condition(kind, left, right)) => {
                if value && matches!(kind, ConditionKind::FloatIdentity(_)) {
                    self.join(MergeRule::FloatIdentity, (left, right));
                }
                kind
            }
            _ => ConditionKind::BoolValue,
        };
        self.admit_bool_node(node, Some(kind), value);
    }
}
