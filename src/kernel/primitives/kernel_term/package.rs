//! First-order packages. A projection is total, yielding Option<T>. The
//! payload is available only to the Some arm of a normal typed match.
use super::*;

impl KernelTerm {
    pub(in crate::kernel) fn packed_type(&self) -> Option<&AlgebraicValueType> {
        match self.node() {
            KernelTermNode::Package {
                operation: PackageOperation::Pack(option),
                ..
            } => option.package_target(),
            _ => None,
        }
    }

    pub(in crate::kernel) fn disjoint_packs(&self, other: &Self) -> bool {
        self.packed_type()
            .zip(other.packed_type())
            .is_some_and(|(a, b)| a.quoted_equality(b) == Some(false))
    }

    /// Form or rebuild a package operation. Only the syntax of the operand
    /// can trigger a reduction here. In particular, two different open
    /// parameters are not evidence that the projection fails.
    pub(in crate::kernel) fn package(
        result: &AlgebraicType,
        operation: &PackageOperation,
        operand: Self,
    ) -> Option<Self> {
        use AlgebraicValueType as Ty;
        use PackageOperation as Op;
        let any = AlgebraicType::any();
        match operation {
            Op::Pack(observation) => {
                let key = observation.package_target()?;
                if result != &any {
                    return None;
                }
                match (key, operand.ty()) {
                    (Ty::Integer, KernelType::Integer) => {}
                    (Ty::Program(t), actual)
                        if t.is_model_value()
                            && KernelType::Program(*t).accepts_operand(actual) => {}
                    (Ty::ObjectPointer(t, class), KernelType::Program(actual))
                        if t == actual
                            && operand.pointer_payload()?.supports_object_class(class) => {}
                    (Ty::Application(_) | Ty::Parameter(_), KernelType::Algebraic(actual))
                        if key == &actual.value_type() => {}
                    _ => return None,
                }
            }
            Op::Tag | Op::Project => {
                if operand.ty() != &KernelType::Algebraic(any) {
                    return None;
                }
                let target = match operation {
                    Op::Tag if result == &AlgebraicType::type_value() => None,
                    Op::Project => Some(result.package_target()?),
                    _ => return None,
                };
                if let KernelTermNode::Package {
                    operation: Op::Pack(source),
                    operand: payload,
                } = operand.node()
                {
                    let source = source.package_target()?;
                    let Some(target) = target else {
                        return Some(Self::type_value(source.clone()));
                    };
                    match source.quoted_equality(target) {
                        Some(true) => {
                            let mut constructor = KernelConstructor::select(result, "Some", 1)?;
                            constructor.push(payload.clone(), |_, _, _| None)?;
                            return Some(constructor.finish()?.into_term());
                        }
                        Some(false) => {
                            return Some(
                                KernelConstructor::select(result, "None", 0)?
                                    .finish()?
                                    .into_term(),
                            );
                        }
                        None => {}
                    }
                }
            }
        }
        Some(Self::intern(
            KernelType::Algebraic(result.clone()),
            KernelTermNode::Package {
                operation: operation.clone(),
                operand,
            },
        ))
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/package.rs");
}
