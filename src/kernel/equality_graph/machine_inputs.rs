//! Graph coordinates for retained operands with generic scalar or argument slots.
use super::*;
use crate::kernel::{KernelTerm, KernelTermNode as Node};

enum GraphOperand<'a> {
    Borrowed(MachineOperandView<'a>),
    Prepared(KernelTerm),
}

pub(super) fn with_graph_machine_operands<const N: usize, R>(
    operands: [MachineOperandView<'_>; N],
    visit: impl FnOnce([MachineOperandView<'_>; N]) -> R,
) -> R {
    let inputs = operands.map(|operand| match operand {
        MachineOperandView::Shared(root) if !root.is_shared_machine_operand() => {
            GraphOperand::Prepared(retained_graph_root(root))
        }
        _ => GraphOperand::Borrowed(operand),
    });
    visit(inputs.each_ref().map(|operand| match operand {
        GraphOperand::Borrowed(view) => *view,
        GraphOperand::Prepared(root) => MachineOperandView::Shared(root),
    }))
}

pub(super) fn retained_graph_root(root: &KernelTerm) -> KernelTerm {
    let mut import = crate::kernel::KernelTermImport::default();
    graph_root(root, |format, term| import.open_machine_input(format, term))
}

/// Only paths to a generic slot need new graph coordinates. Preserve the
/// written operation and carrier on each such path, including repeated children.
pub(super) fn graph_root(
    root: &KernelTerm,
    mut import_slot: impl FnMut(MachineIntegerType, &KernelTerm) -> KernelTerm,
) -> KernelTerm {
    use std::collections::HashMap;
    let mut ready = HashMap::<u64, KernelTerm>::new();
    let mut pending = vec![(root, false)];
    while let Some((term, finish)) = pending.pop() {
        if ready.contains_key(&term.id()) {
            continue;
        }
        if term.is_shared_machine_operand() {
            ready.insert(term.id(), term.clone());
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        if let Some(MachineOperandView::Shared(source)) =
            MachineOperandView::Shared(term).written_argument_operand()
            && source.ty() == term.ty()
            && source.id() != term.id()
        {
            if finish {
                ready.insert(term.id(), ready[&source.id()].clone());
            } else {
                pending.push((term, true));
                pending.push((source, false));
            }
            continue;
        }
        let children: &[KernelTerm] = match term.node() {
            Node::MachineBinary { arguments, .. } => arguments,
            Node::MachineUnary { operand, .. } | Node::MachineCast { operand, .. } => {
                std::slice::from_ref(operand)
            }
            Node::If { arguments } => &arguments[1..],
            Node::Fold(fold) => &fold.arguments,
            Node::Match(matched) => &matched.arguments[1..],
            _ => &[],
        };
        if !finish && !children.is_empty() {
            pending.push((term, true));
            pending.extend(children.iter().map(|child| (child, false)));
            continue;
        }
        let get = |child: &KernelTerm| ready[&child.id()].clone();
        let crate::kernel::KernelType::Program(carrier) = term.ty() else {
            unreachable!("machine graph operand")
        };
        let carrier =
            MachineIntegerType::from_program_type(*carrier).expect("machine graph carrier");
        let prepared = match term.node() {
            Node::MachineBinary {
                format,
                operator,
                arguments,
            } => KernelTerm::machine_binary_shared_as(
                carrier,
                *format,
                *operator,
                arguments.each_ref().map(get),
            ),
            Node::MachineUnary {
                format,
                operator,
                operand,
            } => KernelTerm::machine_unary_shared(*format, *operator, get(operand))
                .with_machine_observation_type(carrier),
            Node::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => KernelTerm::machine_cast_shared(*encoding, *source, *destination, get(operand))
                .with_machine_observation_type(carrier),
            Node::If {
                arguments: [guard, yes, no],
            } => KernelTerm::machine_if_shared(carrier, [guard.clone(), get(yes), get(no)]),
            Node::Fold(fold) => {
                let fold = fold
                    .with_arguments(fold.arguments.each_ref().map(get))
                    .expect("typed fold inputs");
                fold.into_term().with_machine_observation_type(carrier)
            }
            Node::Match(matched) => {
                let mut matched = matched.clone();
                for arm in &mut matched.arguments[1..] {
                    *arm = get(arm);
                }
                matched.into_term().with_machine_observation_type(carrier)
            }
            // The conversion consumes one mathematical Integer handle. This
            // graph coordinate can keep it without expanding its observations.
            Node::IntegerToMachine {
                destination,
                operand,
            } => KernelTerm::from_written_word_slot(
                carrier,
                crate::kernel::WrittenWordSlot::IntegerConversion(
                    crate::kernel::SharedIntegerTerm::from_root(operand.clone()),
                    *destination,
                    Default::default(),
                ),
            ),
            Node::ImportedScalar(input)
                if MachineIntegerType::from_program_type(input.carrier()).is_some() =>
            {
                import_slot(carrier, term)
            }
            _ => unreachable!("generic machine graph slot"),
        };
        ready.insert(term.id(), prepared);
    }
    ready.remove(&root.id()).expect("prepared graph root")
}
