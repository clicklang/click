//! Selected native storage identity for retained Boolean value carriers.
use super::*;

impl KernelTerm {
    /// Compare in the written condition's field order. Only a visited atomic
    /// child needs its nested export spelling, which can differ from the
    /// compatibility output retained by a standalone condition producer.
    pub(in crate::kernel::primitives) fn cmp_written_connective(
        &self,
        written: &OldConditionTerm,
        leaves: &mut std::collections::HashMap<u64, OldConditionTerm>,
    ) -> std::cmp::Ordering {
        use KernelTermNode as Node;
        use OldConditionTerm as Old;
        use std::cmp::Ordering;

        let mut pending = vec![(self, written)];
        while let Some((root, written)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let order = match (root.node(), written) {
                (
                    Node::BoolIf { arguments },
                    Old::BoolIf {
                        condition,
                        then_condition,
                        else_condition,
                    },
                ) => {
                    pending.extend(
                        arguments
                            .iter()
                            .zip([condition.as_ref(), then_condition, else_condition])
                            .rev(),
                    );
                    continue;
                }
                (Node::BoolEqual { arguments }, Old::BoolEqual(left, right)) => {
                    pending.extend(arguments.iter().zip([left.as_ref(), right.as_ref()]).rev());
                    continue;
                }
                // BoolEqual follows BoolIf, and both follow all atomic conditions.
                (Node::BoolEqual { .. }, _) => Ordering::Greater,
                (_, Old::BoolEqual(..)) => Ordering::Less,
                (Node::BoolIf { .. }, _) => Ordering::Greater,
                (_, Old::BoolIf { .. }) => Ordering::Less,
                (Node::BoolLiteral(value), _) => Old::Constant(*value).cmp(written),
                (Node::Variable(variable), _) => Old::Variable(*variable).cmp(written),
                _ => {
                    let leaf = leaves.entry(root.id()).or_insert_with(|| {
                        KernelTermExport::condition(root).expect("written Boolean leaf")
                    });
                    (*leaf).cmp(written)
                }
            };
            if !order.is_eq() {
                return order;
            }
        }
        Ordering::Equal
    }

    /// A native constructor already produced this exact output. Reuse it in
    /// the existing compatibility slot; reading it must not export its operands
    /// again or change its canonical native spelling.
    pub(crate) fn retain_old_condition_output(&self, value: OldConditionTerm) {
        if matches!(self.node(), KernelTermNode::BoolLiteral(_)) {
            return;
        }
        self.0.argument_leaf.get_or_init(|| {
            Box::new(PureFunctionArgument::Value(ProgramValue::Bool(
                OldMachineTerm::BoolCast {
                    to: MachineIntegerType::UInt8,
                    value: Box::new(value),
                },
            )))
        });
    }

    /// Borrow an output already supplied by a native producer or requested by
    /// a compatibility consumer. This must not initialize the slot: its
    /// initializer itself reads BooleanOperandView::native().
    pub(crate) fn cached_condition_output(&self) -> Option<&OldConditionTerm> {
        let PureFunctionArgument::Value(ProgramValue::Bool(OldMachineTerm::BoolCast {
            value, ..
        })) = self.0.argument_leaf.get()?.as_ref()
        else {
            return None;
        };
        Some(value)
    }

    pub(crate) fn old_boolean_value(&self) -> Option<&ProgramValue> {
        let PureFunctionArgument::Value(value) = self.old_boolean_argument()? else {
            unreachable!("Boolean storage descriptor")
        };
        Some(value)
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
                            OldMachineTerm::Variable(*variable),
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
        Some(
            self.0
                .argument_leaf
                .get_or_init(|| {
                    let condition = BooleanOperandView::Shared(self)
                        .identity_leaf()
                        .into_owned();
                    // Integer comparison export constructs a nonconstant
                    // condition directly. Its storage wrapper needs no second
                    // constant-folding constructor.
                    let value = if matches!(self.node(), KernelTermNode::IntegerCompare { .. }) {
                        OldMachineTerm::BoolCast {
                            to: MachineIntegerType::UInt8,
                            value: Box::new(condition),
                        }
                    } else {
                        OldMachineTerm::bool_cast(MachineIntegerType::UInt8, condition)
                    };
                    Box::new(PureFunctionArgument::Value(ProgramValue::Bool(value)))
                })
                .as_ref(),
        )
    }
}
