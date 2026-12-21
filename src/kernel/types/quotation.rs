//! A quotation uses the same logical key as a generic argument. Only
//! fixed type formers have constructor rules. A rigid parameter can still
//! coincide with any other parameter or concrete type at instantiation.
use super::{AlgebraicValueType as Ty, ProgramType};

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel) enum TypeHead {
    Integer,
    Program(ProgramType),
    Pointer,
    Array(u32),
    Slice,
    Application(String),
}

pub(in crate::kernel) enum TypeLayer {
    Parameter(String),
    Constructor(TypeHead, Vec<Ty>),
}

impl Ty {
    /// Expose one layer without opening a declaration. Preserve declarator
    /// structure so that T = U implies T* = U* under an abstract proof.
    pub(in crate::kernel) fn type_layer(&self) -> TypeLayer {
        use TypeLayer::{Constructor, Parameter};
        match self {
            Self::Parameter(name) => Parameter(name.clone()),
            Self::Program(ProgramType::Parameter(name)) if name.algebraic_type().is_parameter() => {
                Parameter(name.name().to_owned())
            }
            Self::Program(ProgramType::Pointer(inner))
            | Self::ObjectPointer(ProgramType::Pointer(inner), _) => {
                Constructor(TypeHead::Pointer, vec![Self::Program(inner.get())])
            }
            Self::Program(ProgramType::Array(inner, n)) => {
                Constructor(TypeHead::Array(*n), vec![Self::Program(inner.get())])
            }
            Self::Program(ProgramType::Slice(inner)) => {
                Constructor(TypeHead::Slice, vec![Self::Program(inner.get())])
            }
            Self::Program(ty) | Self::ObjectPointer(ty, _) => {
                Constructor(TypeHead::Program(*ty), vec![])
            }
            Self::Integer => Constructor(TypeHead::Integer, vec![]),
            Self::Application(app) => Constructor(
                TypeHead::Application(app.name().to_owned()),
                app.arguments().to_vec(),
            ),
        }
    }

    /// Syntactic equality and disjointness of the written types. This
    /// operation has no path context. Shared applications are visited once.
    pub(in crate::kernel) fn quoted_equality(&self, other: &Self) -> Option<bool> {
        use TypeLayer::{Constructor, Parameter};
        let mut pending = vec![(self.clone(), other.clone())];
        let mut seen = std::collections::HashSet::new();
        let mut result = Some(true);
        while let Some((left, right)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if left == right || !seen.insert((left.clone(), right.clone())) {
                continue;
            }
            match (left.type_layer(), right.type_layer()) {
                (Constructor(a, xs), Constructor(b, ys)) => {
                    if a != b || xs.len() != ys.len() {
                        return Some(false);
                    }
                    pending.extend(xs.into_iter().zip(ys));
                }
                (Parameter(a), Parameter(b)) if a == b => {}
                _ => result = None,
            }
        }
        result
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/types/quotation.rs");
}
