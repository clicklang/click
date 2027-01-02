//! Substitute the scalar inputs of a returned loan using pure usize
//! arithmetic over entry values and registered read-only observations.
use super::*;
use crate::languages::rust::{
    LoanOperator,
    loans::{MAX_DEPTH, TOO_LARGE},
};

impl LoanInput {
    /// Simultaneous substitution at one forwarding edge. The caller's
    /// expressions already name its parameters and must not be rebound.
    pub(super) fn substitute(&self, actual: &[Self]) -> Result<Self, String> {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Parameter(i) => actual.get(*i).cloned().ok_or_else(|| NO_ORIGIN.into()),
            Self::Observed { receiver, observer } => Ok(Self::Observed {
                receiver: parameter_at(actual, *receiver)?,
                observer: *observer,
            }),
            Self::Usize(_) => Ok(self.clone()),
            Self::Computed(expr) => Self::binary(
                expr.operator,
                expr.left.substitute(actual)?,
                expr.right.substitute(actual)?,
            ),
        }
    }
}

pub(super) struct Inputs<'a, 'index> {
    function: &'a Function,
    functions: &'index BTreeMap<&'index str, &'index Function>,
    parameters: BTreeMap<&'a MirLocalId, usize>,
    definitions: BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    results: BTreeMap<u32, (usize, &'a MirCallee)>,
    resolved: BTreeMap<&'a MirLocalId, LoanInput>,
}

impl<'a, 'index> Inputs<'a, 'index> {
    pub(super) fn new(
        function: &'a Function,
        functions: &'index BTreeMap<&'index str, &'index Function>,
        definitions: BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
        results: BTreeMap<u32, (usize, &'a MirCallee)>,
    ) -> Self {
        Self {
            function,
            functions,
            parameters: function
                .parameters
                .iter()
                .enumerate()
                .map(|(i, p)| (&p.name, i))
                .collect(),
            definitions,
            results,
            resolved: BTreeMap::new(),
        }
    }

    pub(super) fn arguments(&mut self, args: &'a [E]) -> Result<Vec<LoanInput>, String> {
        args.iter().map(|arg| self.input(arg, 0)).collect()
    }

    /// For a checked definition the backing must still be an entry
    /// parameter, even when the actual scalar arguments are private.
    pub(super) fn owner(&mut self, arg: &'a E) -> Result<usize, String> {
        let LoanInput::Parameter(receiver) = self.input(arg, 0)? else {
            return Err(NO_ORIGIN.into());
        };
        Ok(receiver)
    }

    /// Charon can keep the observer in a named local or inline its
    /// result step. Both routes must lead to the same direct call.
    fn observation(&mut self, block: usize, depth: usize) -> Result<LoanInput, String> {
        let mir = self.function.mir.as_ref().ok_or(NO_ORIGIN)?;
        let T::Call {
            function: MirCallee::Direct(target),
            arguments,
            owned_arguments,
            ..
        } = &mir.blocks[block].terminator
        else {
            return Err(NO_ORIGIN.into());
        };
        let method = self.functions.get(target.as_str()).ok_or(NO_ORIGIN)?;
        let observer = standard_library::LoanObserver::resolve(method).ok_or(NO_ORIGIN)?;
        let [argument] = arguments.as_slice() else {
            return Err(NO_ORIGIN.into());
        };
        if !owned_arguments.is_empty() || depth > MAX_DEPTH {
            return Err(NO_ORIGIN.into());
        }
        let LoanInput::Parameter(receiver) = self.input(argument, depth + 1)? else {
            return Err(NO_ORIGIN.into());
        };
        if !accepts(
            &method.parameters[0].value_type,
            &self.function.parameters[receiver].value_type,
        ) {
            return Err(NO_ORIGIN.into());
        }
        Ok(LoanInput::Observed { receiver, observer })
    }

    fn input(&mut self, mut arg: &'a E, depth: usize) -> Result<LoanInput, String> {
        // Remove a definition before visiting its inputs to reject cycles.
        // Keep copy chains iterative and memoize shared intermediates.
        let mut copies = Vec::new();
        let value = loop {
            crate::instrumentation::record_deterministic_work(1);
            match arg {
                E::CallResult { call, function, .. } => {
                    let &(block, callee) = self.results.get(call).ok_or(NO_ORIGIN)?;
                    if function != callee {
                        return Err(NO_ORIGIN.into());
                    }
                    break self.observation(block, depth)?;
                }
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
                    if depth >= MAX_DEPTH {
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
            copies.push(name);
            match self.definitions.remove(name).flatten().ok_or(NO_ORIGIN)? {
                Definition::Copy(value) => arg = value,
                Definition::Call(block) => break self.observation(block, depth)?,
            }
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
    use crate::languages::rust::loans::MAX_OPERATIONS;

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
