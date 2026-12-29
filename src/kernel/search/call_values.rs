//! Planning for omitted call-map values. A step lends its plan to the
//! evaluation of its arguments, then retains the choices in the written
//! call map. The plan supplies values only, never a resource or a proof.
use crate::kernel::literal_bytes::{ByteTest, byte_clause, non_marker_prefix};
use crate::kernel::prelude::*;
use crate::kernel::{MachineIntegerConstant, MachineIntegerType};
use std::sync::{Arc, Mutex};

#[derive(Clone, Debug)]
pub struct CallValuePlan {
    function: String,
    inferred: Arc<Mutex<BTreeMap<String, InferredValue>>>,
}

/// A parameter's value on the first path, and the first other value a later
/// path of the same call has. Each path is checked at its own value.
#[derive(Clone, Debug)]
struct InferredValue {
    value: StoredProgramValue,
    other: Option<StoredProgramValue>,
}

/// One written call map can't give a parameter two values. A caller that
/// ends with one path must refuse this. Several paths split the proof first.
#[derive(Clone, Debug)]
pub struct ConflictingCallValues {
    pub parameter: String,
    pub values: [StoredProgramValue; 2],
}

// A plan belongs to one statement attempt. Clones of that attempt share
// its output, even if the argument evaluation takes several paths.
impl PartialEq for CallValuePlan {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inferred, &other.inferred)
    }
}

impl Eq for CallValuePlan {}

impl CallValuePlan {
    pub fn new(function: &str) -> Self {
        Self {
            function: function.to_owned(),
            inferred: Default::default(),
        }
    }

    pub fn install(&self, mut environment: ExecutionEnvironment) -> ExecutionEnvironment {
        environment.call_value_plan = Some(self.clone());
        environment
    }

    pub fn function(&self) -> &str {
        &self.function
    }

    pub fn arguments(&self) -> Result<Vec<(String, StoredProgramValue)>, ConflictingCallValues> {
        self.inferred
            .lock()
            .unwrap()
            .iter()
            .map(|(name, inferred)| match &inferred.other {
                None => Ok((name.clone(), inferred.value.clone())),
                Some(other) => Err(ConflictingCallValues {
                    parameter: name.clone(),
                    values: [inferred.value.clone(), other.clone()],
                }),
            })
            .collect()
    }

    fn record(&self, parameter: &str, value: &StoredProgramValue) {
        let mut inferred = self.inferred.lock().unwrap();
        match inferred.get_mut(parameter) {
            None => {
                inferred.insert(
                    parameter.to_owned(),
                    InferredValue {
                        value: value.clone(),
                        other: None,
                    },
                );
            }
            Some(first) if first.other.is_none() && first.value != *value => {
                first.other = Some(value.clone());
            }
            Some(_) => {}
        }
    }

    pub(in crate::kernel) fn infer(
        &self,
        function: &str,
        parameter: &ProgramParameter,
        definition: &CompositeResourceDefinition,
        arguments: &ResourceFieldValues,
        position: usize,
        assumptions: &PureFactContext,
    ) -> Option<StoredProgramValue> {
        if function != self.function
            || crate::instrumentation::replay_forbids_discovery("literal call argument selection")
            || definition.is_recursive()
            || definition.has_conditional_body()
            || definition.matched.is_some()
            || definition.owns_population_authority()
            || !definition.witnesses().is_empty()
            || !definition.facts_are_borrow_stable()
        {
            return None;
        }
        let length = definition.parameters().get(position)?;
        let format = MachineIntegerType::from_program_type(parameter.program_type())?;
        if length.program_type() != parameter.program_type() {
            return None;
        }
        let (pointer, marker) = first_marker(definition, length.binding_name(), format)?;
        // Read directly from the retained argument or its one indexed
        // literal alias. Cloning the address would copy the entire byte array.
        let argument = arguments.program_value(pointer)?;
        let written = argument.shared_pointer()?.node().address.written().ok()?;
        let address = if matches!(written.base, AddressBase::StringLiteral { .. }) {
            written
        } else {
            assumptions
                .equality_graph
                .unique_string_literal_alias(written)?
        };
        let AddressBase::StringLiteral { bytes, .. } = &address.base else {
            return None;
        };
        let offset = usize::try_from(address.offset.as_const()?).ok()?;
        let count = prefix_length(bytes.get(offset..)?, marker)?;
        let constant = MachineIntegerConstant::from_unsigned(format, count as u128)?;
        let value: StoredProgramValue = format.constant_value(constant)?.into();
        // Paths of one call can pass different literals, as `c ? "abc" : "a"`
        // does. Each is checked at its own length.
        self.record(parameter.name(), &value);
        Some(value)
    }
}

fn prefix_length(bytes: &[u8], marker: u8) -> Option<usize> {
    let n = non_marker_prefix(bytes, marker)?;
    (n < bytes.len()).then_some(n)
}

/// Pair p[n] == c with forall k in [0, n), p[k] != c. Both the pointer
/// binding and the byte must agree. Other clauses stay with the ordinary
/// resource transfer, including bounds and definedness.
fn first_marker(
    definition: &CompositeResourceDefinition,
    length: &BindingName,
    format: MachineIntegerType,
) -> Option<(usize, u8)> {
    let mut ends = BTreeSet::new();
    let mut prefixes = BTreeSet::new();
    for fact in definition.facts() {
        crate::instrumentation::record_deterministic_work(1);
        let Some(clause) = byte_clause(fact) else {
            continue;
        };
        if clause.length != length {
            continue;
        }
        match clause.test {
            ByteTest::At(byte) => {
                ends.insert((clause.pointer, byte));
            }
            ByteTest::ExcludedBefore(ty, byte) if ty == format => {
                prefixes.insert((clause.pointer, byte));
            }
            _ => {}
        }
    }
    let mut pairs = ends.intersection(&prefixes);
    let &(pointer, byte) = pairs.next()?;
    if pairs.next().is_some() {
        return None;
    }
    let position = definition
        .parameters()
        .iter()
        .position(|parameter| parameter.binding_name() == pointer)?;
    Some((position, byte))
}

#[cfg(test)]
#[path = "../../scaling_tests/kernel/search/call_values.rs"]
mod scaling_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_plan_with_two_values_for_a_parameter_gives_no_call_map() {
        let length = |bits: u64| StoredProgramValue::from(ProgramValue::uint64_literal(bits));
        let plan = CallValuePlan::new("measure");
        plan.record("n", &length(3));
        plan.record("m", &length(2));
        plan.record("n", &length(3));
        let same = plan.arguments().expect("the paths agree");
        assert_eq!(
            same,
            [("m".to_owned(), length(2)), ("n".to_owned(), length(3))]
        );
        for bits in [1, 4, 3] {
            plan.record("n", &length(bits));
        }
        let conflict = plan.arguments().expect_err("one map has one value for `n`");
        assert_eq!(conflict.parameter, "n");
        assert_eq!(conflict.values, [length(3), length(1)]);
    }
}
