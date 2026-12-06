//! Written machine match identity. Display names remain on the typed producer.
use super::*;
use std::hash::{Hash, Hasher};

#[derive(Clone, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::kernel::primitives) struct RetainedMatchWord {
    scrutinee: AlgebraicTerm,
    arms: Vec<Arm>,
}

#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
struct Arm {
    variant: String,
    bindings: Vec<AlgebraicValue>,
    body: WideWordProducer,
}

impl RetainedMatchWord {
    pub(in crate::kernel::primitives) const RANK: isize = 8;

    pub(super) fn algebraic_leaf(term: &KernelTerm) -> Option<AlgebraicTerm> {
        let KernelType::Algebraic(algebraic_type) = term.ty() else {
            return None;
        };
        let node = match term.node() {
            KernelTermNode::Variable(variable) => AlgebraicTermNode::Variable(*variable),
            KernelTermNode::Constructor(constructor) if constructor.fields.is_empty() => {
                AlgebraicTermNode::Constructor {
                    variant: constructor.variant.clone(),
                    fields: Vec::new(),
                }
            }
            KernelTermNode::AlgebraicRead(read) => {
                let (point, address) = read.parts();
                AlgebraicTermNode::MemoryLoad {
                    point: point.clone(),
                    pointer: Box::new(address.written().ok()?.clone()),
                }
            }
            _ => return None,
        };
        Some(AlgebraicTerm {
            algebraic_type: algebraic_type.clone(),
            node,
        })
    }

    pub(super) fn declaration(term: &KernelTerm) -> Option<AlgebraicValue> {
        match (term.ty(), term.node()) {
            (KernelType::Algebraic(_), KernelTermNode::Variable(_)) => {
                Self::algebraic_leaf(term).map(AlgebraicValue::Algebraic)
            }
            (KernelType::Integer, KernelTermNode::Variable(variable)) => {
                Some(AlgebraicValue::Integer(IntegerTerm::Variable(*variable)))
            }
            (KernelType::Program(ty), _) => {
                let format = MachineIntegerType::from_program_type(*ty)?;
                let Some(WrittenMachineLeaf::Variable(variable)) =
                    MachineOperandView::Shared(term).written_leaf()
                else {
                    return None;
                };
                if crate::kernel::is_load_variable(&variable) {
                    return None;
                }
                Some(AlgebraicValue::Program(format.symbolic_value(variable)))
            }
            _ => None,
        }
    }

    pub(super) fn from_root<const SIGNED: bool>(
        root: &KernelTerm,
    ) -> Option<RetainedWord64<SIGNED>> {
        let KernelTermNode::Match(matched) = root.node() else {
            return None;
        };
        let scrutinee = Self::algebraic_leaf(matched.arguments.first()?)?;
        let arms = matched
            .arms
            .iter()
            .zip(&matched.arguments[1..])
            .map(|(arm, body)| {
                crate::instrumentation::record_deterministic_work(1);
                // A nested match needs a shared structural walk spanning the
                // two sets of declarations. Do not approximate its key.
                if matches!(body.node(), KernelTermNode::Match(_)) {
                    return None;
                }
                Some(Arm {
                    variant: arm.variant.clone(),
                    bindings: arm
                        .bindings
                        .iter()
                        .map(Self::declaration)
                        .collect::<Option<_>>()?,
                    body: RetainedWord64::<SIGNED>::from_exact_root(body)?.0,
                })
            })
            .collect::<Option<_>>()?;
        Some(RetainedWord64(WideWordProducer::Atom(
            root.clone(),
            ExactWrittenKey::Match(std::sync::Arc::new(Self { scrutinee, arms })),
        )))
    }
}

impl Hash for RetainedMatchWord {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Self::RANK.hash(state);
        self.scrutinee.hash(state);
        self.arms.hash(state);
    }
}

impl std::fmt::Debug for RetainedMatchWord {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RetainedMatchWord")
            .field(
                "variants",
                &self.arms.iter().map(|arm| &arm.variant).collect::<Vec<_>>(),
            )
            .finish()
    }
}
