//! The scalar part of a returned loan is a substitution, not a second
//! execution of the callee. Admit only pure usize arithmetic over entry
//! values. In particular, never chase a load or an arbitrary call.
use super::*;
use crate::languages::rust::{LoanCalculation, LoanOperator};
use std::sync::Arc;

// The contract spells every operation in parentheses. As with composed
// generic types, bound both nesting and expansion (e.g. repeated f(i+i)).
const MAX_DEPTH: usize = 16;
const MAX_OPERATIONS: usize = 512;
const TOO_LARGE: &str =
    "unsupported Rust construct: computed loan argument exceeds the expression limit";

impl LoanInput {
    fn binary(operator: LoanOperator, left: Self, right: Self) -> Result<Self, String> {
        let size = |arg: &Self| match arg {
            Self::Computed(expr) => (expr.depth, expr.operations),
            _ => (0, 0),
        };
        let (ld, ln) = size(&left);
        let (rd, rn) = size(&right);
        let depth = 1 + ld.max(rd);
        let operations = 1 + ln + rn;
        if depth > MAX_DEPTH || operations > MAX_OPERATIONS {
            return Err(TOO_LARGE.into());
        }
        Ok(Self::Computed(Arc::new(LoanCalculation {
            operator,
            left,
            right,
            depth,
            operations,
        })))
    }

    /// Simultaneous substitution at one forwarding edge. The caller's
    /// expressions already name its parameters and must not be rebound.
    pub(super) fn substitute(&self, actual: &[Self]) -> Result<Self, String> {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Parameter(i) => actual.get(*i).cloned().ok_or_else(|| NO_ORIGIN.into()),
            Self::Usize(_) => Ok(self.clone()),
            Self::Computed(expr) => Self::binary(
                expr.operator,
                expr.left.substitute(actual)?,
                expr.right.substitute(actual)?,
            ),
        }
    }
}

pub(super) struct Inputs<'a> {
    function: &'a Function,
    parameters: BTreeMap<&'a MirLocalId, usize>,
    definitions: BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    resolved: BTreeMap<&'a MirLocalId, LoanInput>,
}

impl<'a> Inputs<'a> {
    pub(super) fn new(
        function: &'a Function,
        definitions: BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    ) -> Self {
        Self {
            function,
            parameters: function
                .parameters
                .iter()
                .enumerate()
                .map(|(i, p)| (&p.name, i))
                .collect(),
            definitions,
            resolved: BTreeMap::new(),
        }
    }

    pub(super) fn arguments(&mut self, args: &'a [E]) -> Result<Vec<LoanInput>, String> {
        args.iter().map(|arg| self.input(arg, 0)).collect()
    }

    fn input(&mut self, mut arg: &'a E, depth: usize) -> Result<LoanInput, String> {
        // Remove a definition before visiting its inputs to reject cycles.
        // Keep copy chains iterative and memoize shared intermediates.
        let mut copies = Vec::new();
        let value = loop {
            crate::instrumentation::record_deterministic_work(1);
            match arg {
                E::UsizeInteger { value }
                | E::UnsignedInteger {
                    value,
                    value_type: Type::Usize,
                } => {
                    break LoanInput::Usize(*value);
                }
                E::Binary {
                    operator,
                    left_type: Type::Usize,
                    right_type: Type::Usize,
                    left,
                    right,
                } => {
                    if depth == MAX_DEPTH {
                        return Err(TOO_LARGE.into());
                    }
                    let op = match operator.as_str() {
                        "add" => LoanOperator::Add,
                        "sub" => LoanOperator::Subtract,
                        "mul" => LoanOperator::Multiply,
                        "div" => LoanOperator::Divide,
                        "rem" => LoanOperator::Remainder,
                        _ => return Err(NO_ORIGIN.into()),
                    };
                    let left = self.input(left, depth + 1)?;
                    let right = self.input(right, depth + 1)?;
                    if [&left, &right]
                        .iter()
                        .any(|v| input_type(self.function, v) != &Type::Usize)
                    {
                        return Err(NO_ORIGIN.into());
                    }
                    break LoanInput::binary(op, left, right)?;
                }
                _ => {}
            }
            let name = local(arg).ok_or(NO_ORIGIN)?;
            if let Some(&index) = self.parameters.get(name) {
                if self.definitions.contains_key(name) {
                    return Err(NO_ORIGIN.into());
                }
                break LoanInput::Parameter(index);
            }
            if let Some(value) = self.resolved.get(name) {
                break value.clone();
            }
            let Some(Definition::Copy(value)) = self.definitions.remove(name).flatten() else {
                return Err(NO_ORIGIN.into());
            };
            copies.push(name);
            arg = value;
        };
        for name in copies {
            self.resolved.insert(name, value.clone());
        }
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn composition_rejects_exponential_and_deep_arguments() {
        for repeat in [true, false] {
            let increment = LoanInput::binary(
                LoanOperator::Add,
                LoanInput::Parameter(0),
                if repeat {
                    LoanInput::Parameter(0)
                } else {
                    LoanInput::Usize(1)
                },
            )
            .unwrap();
            let mut value = LoanInput::Parameter(0);
            let steps = if repeat {
                MAX_OPERATIONS.ilog2() as usize
            } else {
                MAX_DEPTH
            };
            for _ in 0..steps {
                value = increment.substitute(&[value]).unwrap();
            }
            assert_eq!(increment.substitute(&[value]).unwrap_err(), TOO_LARGE);
        }
    }
}
