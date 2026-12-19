//! The address and displacement rules select different scalar operations.
//! A guard is never an address occurrence in this projection. The scalar
//! owner retains its own arithmetic reductions when rebuilding the result.
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Operation, Slot, Step, Visits, WalkError, WalkResult,
};

/// A selected integer expression exposes its operators and both value
/// branches. An unsized input and a comparison expose only the operations
/// admitted by the cited equality. Neither form exposes an If guard.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum PointerRewriteScope {
    Address,
    Offset,
    SharedAddress,
    SharedOffset,
}

impl PointerRewriteScope {
    pub(super) fn shared(self) -> Self {
        match self {
            Self::Address | Self::SharedAddress => Self::SharedAddress,
            Self::Offset | Self::SharedOffset => Self::SharedOffset,
        }
    }

    fn scalar(self) -> Self {
        match self {
            Self::Address | Self::SharedAddress => Self::Address,
            Self::Offset | Self::SharedOffset => Self::Offset,
        }
    }

    fn follows(self, node: &KernelTermNode) -> bool {
        use KernelTermNode as Node;
        use MachineBinaryOp as Op;
        use MachineIntegerType as T;
        if matches!(self, Self::SharedAddress | Self::SharedOffset)
            && matches!(
                node,
                Node::MachineUnary { .. }
                    | Node::MachineBinary { .. }
                    | Node::MachineCast { .. }
                    | Node::MachineWordCall { .. }
                    | Node::If { .. }
            )
        {
            return true;
        }
        match self {
            Self::Address | Self::SharedAddress => matches!(
                node,
                Node::MachineBinary {
                    format: T::Int32 | T::UInt32,
                    operator: Op::Add | Op::Subtract | Op::Multiply,
                    ..
                } | Node::MachineBinary {
                    format: T::Int32,
                    operator: Op::Divide | Op::Remainder,
                    ..
                }
            ),
            Self::Offset | Self::SharedOffset => matches!(
                node,
                Node::FloatNegate { .. }
                    | Node::FloatBinary { .. }
                    | Node::FloatConvert { .. }
                    | Node::MachineUnary { .. }
                    | Node::MachineBinary { .. }
                    | Node::MachineCast { .. }
                    | Node::MachineWordCall { .. }
            ),
        }
    }
}

fn read_operand(ty: ProgramType, read: WrittenMachineRead) -> KernelTerm {
    if let Some(format) = MachineIntegerType::from_program_type(ty) {
        KernelTerm::from_owned_machine_read(format, read)
    } else {
        // The raw bits may have come from an integer load. Preserve
        // its selected kind even when this call observes it as a float.
        crate::kernel::primitives::WrittenWordSlot::Read(read, std::sync::OnceLock::new())
            .numeric_operand(ty)
    }
}

pub(super) fn rewrite_pointer_reads(
    root: &KernelTerm,
    scope: PointerRewriteScope,
    rewrite_pointer: &impl Fn(&Address) -> Option<Address>,
) -> Option<KernelTerm> {
    root.fold_scoped(&mut Reads {
        scope,
        rewrite_pointer,
        mapped: &mut HashMap::new(),
    })
    .ok()
}

struct Reads<'a> {
    scope: PointerRewriteScope,
    rewrite_pointer: &'a dyn Fn(&Address) -> Option<Address>,
    mapped: &'a mut HashMap<(u64, PointerRewriteScope), KernelTerm>,
}

impl Reads<'_> {
    /// A retained scalar slot can expose a narrower set of operations.
    /// Its producer shares the memo with the enclosing expression.
    fn map(&mut self, root: &KernelTerm, scope: PointerRewriteScope) -> Option<KernelTerm> {
        root.fold_scoped(&mut Reads {
            scope,
            rewrite_pointer: self.rewrite_pointer,
            mapped: self.mapped,
        })
        .ok()
    }

    fn leaf(&mut self, term: &KernelTerm, ty: ProgramType) -> Option<KernelTerm> {
        use KernelTermNode as Node;
        let scope = self.scope;
        let rewrite_pointer = self.rewrite_pointer;
        Some(if let Node::Variable(variable) = term.node() {
            if let Some((point, address, kind, bytes)) = named_scalar_read(variable) {
                let rewritten = rewrite_pointer(&address)?;
                if rewritten == address {
                    term.clone()
                } else {
                    read_operand(
                        ty,
                        crate::kernel::eval::canonical_written_read_at_width(
                            &point, &rewritten, kind, bytes,
                        ),
                    )
                }
            } else {
                term.clone()
            }
        } else if let Some(parts) = term.float_read_parts().or_else(|| {
            term.integer_read_form()?;
            MachineOperandView::Shared(term).read_point()
        }) {
            let read = crate::kernel::eval::read_observation_at(parts);
            let address = rewrite_pointer(&read.pointer)?;
            if address == read.pointer {
                term.clone()
            } else {
                let selected = crate::kernel::eval::select_exact_scalar_cell(
                    &read.point,
                    &address,
                    read.kind,
                    read.bytes,
                );
                read_operand(ty, selected.written_read(read.kind))
            }
        } else {
            match term.node() {
                Node::IntegerAddress {
                    address,
                    object_class,
                    ..
                } if scope.scalar() == PointerRewriteScope::Offset => {
                    KernelTerm::rewritten_integer_address(
                        MachineIntegerType::from_program_type(ty)?,
                        &rewrite_pointer(address.written().ok()?)?,
                        object_class.clone(),
                    )
                }
                Node::ObservedArgument(_) | Node::CallArgument(_) | Node::NativeDescriptor(_)
                    if let Some(operand) = FloatOperandView::argument_root(term) =>
                {
                    let moved = self.map(operand, scope)?;
                    if &moved == operand {
                        term.clone()
                    } else {
                        moved
                    }
                }
                Node::ImportedScalar(_) | Node::WrittenMachine(_)
                    if scope.scalar() == PointerRewriteScope::Offset
                        || term.node().written_word_slots().is_none() =>
                {
                    term.map_word_slot_roots(|input| self.map(input, scope.scalar()))?
                }
                _ => term.clone(),
            }
        })
    }
}

impl Operation for Reads<'_> {
    type Value = KernelTerm;

    fn visits(&self) -> Visits {
        // No binders are in scope here. The owner memo also accounts for
        // the rule on the far side of a descriptor.
        Visits::Occurrences
    }

    fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<KernelTerm>> {
        let key = (term.id(), self.scope);
        if let Some(previous) = self.mapped.get(&key) {
            return Ok(Step::Done(previous.clone()));
        }
        let KernelType::Program(ty) = term.ty() else {
            return Err(WalkError::Invalid);
        };
        if self.scope.follows(term.node()) {
            return Ok(Step::Descend);
        }
        let result = self.leaf(term, *ty).ok_or(WalkError::Opaque)?;
        self.mapped.insert(key, result.clone());
        Ok(Step::Done(result))
    }

    fn input(&mut self, term: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<KernelTerm>> {
        Ok(
            (slot.index == 0 && matches!(term.node(), KernelTermNode::If { .. }))
                .then(|| slot.value.clone()),
        )
    }

    fn finish(
        &mut self,
        term: &KernelTerm,
        _: &BindingStack,
        inputs: Vec<KernelTerm>,
    ) -> WalkResult<KernelTerm> {
        use KernelTermNode as Node;
        let result = match term.node() {
            Node::FloatBinary { .. } | Node::FloatNegate { .. } | Node::FloatConvert { .. } => {
                term.rebuild_float_operation(|child| self.mapped[&(child.id(), self.scope)].clone())
            }
            Node::If { .. } => {
                rebuild_transported_machine_node(term, &inputs[1..]).ok_or(WalkError::Invalid)?
            }
            _ => rebuild_transported_machine_node(term, &inputs).ok_or(WalkError::Invalid)?,
        };
        self.mapped.insert((term.id(), self.scope), result.clone());
        Ok(result)
    }
}
