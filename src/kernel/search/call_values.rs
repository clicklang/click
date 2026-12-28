//! Planning for omitted call-map values. A step lends its plan to the
//! evaluation of its arguments, then retains the choices in the written
//! call map. The plan supplies values only, never a resource or a proof.
use crate::kernel::prelude::*;
use crate::kernel::{MachineIntegerConstant, MachineIntegerType};
use std::sync::{Arc, Mutex};

#[derive(Clone, Debug)]
pub struct CallValuePlan {
    function: String,
    inferred: Arc<Mutex<BTreeMap<String, StoredProgramValue>>>,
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

    pub fn arguments(&self) -> Vec<(String, StoredProgramValue)> {
        self.inferred
            .lock()
            .unwrap()
            .iter()
            .map(|(name, value)| (name.clone(), value.clone()))
            .collect()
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
        let mut inferred = self.inferred.lock().unwrap();
        let selected = inferred
            .entry(parameter.name().to_owned())
            .or_insert_with(|| value.clone());
        // Expansion has one map for the entire statement.
        (selected == &value).then_some(value)
    }
}

fn prefix_length(bytes: &[u8], marker: u8) -> Option<usize> {
    for (index, &byte) in bytes.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        if index.is_multiple_of(256)
            && crate::instrumentation::exceeded_verification_limit_context().is_some()
        {
            return None;
        }
        if byte == marker {
            return Some(index);
        }
    }
    None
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
        if let Some((pointer, index, byte)) = byte_test(fact, ComparisonOperator::Equal)
            && binding(index) == Some(length)
        {
            ends.insert((pointer, byte));
        } else if let Some(prefix) = prefix_test(fact, length, format) {
            prefixes.insert(prefix);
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

fn prefix_test<'a>(
    fact: &'a SpecProposition,
    length: &BindingName,
    format: MachineIntegerType,
) -> Option<(&'a BindingName, u8)> {
    use SpecProposition::*;
    let (variable, body) = match fact {
        ForAllMachineInteger {
            variable,
            integer_type,
            body,
            ..
        } if *integer_type == format => (variable, body),
        ForAllInt32 { variable, body, .. } if format == MachineIntegerType::Int32 => {
            (variable, body)
        }
        _ => return None,
    };
    let Implies(guard, conclusion) = body.as_ref() else {
        return None;
    };
    let bound = |expr: &SpecExpression| {
        value(expr).and_then(|v| v.written_machine()?.1.variable()) == Some(variable)
    };
    let upper = match guard.as_ref() {
        And(lower, upper) => {
            let Comparison {
                left,
                operator: ComparisonOperator::LessEqual,
                right,
            } = lower.as_ref()
            else {
                return None;
            };
            if byte(left) != Some(0) || !bound(right) {
                return None;
            }
            upper.as_ref()
        }
        upper if !format.is_signed() => upper,
        _ => return None,
    };
    let Comparison {
        left,
        operator: ComparisonOperator::LessThan,
        right,
    } = upper
    else {
        return None;
    };
    if !bound(left) || binding(right) != Some(length) {
        return None;
    }
    let (pointer, index, marker) = byte_test(conclusion, ComparisonOperator::NotEqual)?;
    bound(index).then_some((pointer, marker))
}

fn byte_test(
    fact: &SpecProposition,
    expected: ComparisonOperator,
) -> Option<(&BindingName, &SpecExpression, u8)> {
    let SpecProposition::Comparison {
        left,
        operator,
        right,
    } = fact
    else {
        return None;
    };
    if *operator != expected {
        return None;
    }
    let (load, marker) = if let Some(marker) = byte(right) {
        (left, marker)
    } else {
        (right, byte(left)?)
    };
    let SpecExpression::MemoryLoad {
        point: SpecPoint::Current,
        value_type: ProgramType::UInt8,
        pointer,
        exact: false,
    } = load
    else {
        return None;
    };
    let SpecExpression::PointerOffset {
        pointer,
        elements,
        byte_width: 1,
    } = pointer.as_ref()
    else {
        return None;
    };
    Some((binding(pointer)?, elements, marker))
}

fn binding(expr: &SpecExpression) -> Option<&BindingName> {
    match expr {
        SpecExpression::ProgramExpression(ProgramExpression::Variable(name)) => Some(name),
        _ => None,
    }
}

fn value(expr: &SpecExpression) -> Option<&ExecutionValue> {
    match expr {
        SpecExpression::Value(value)
        | SpecExpression::ProgramExpression(ProgramExpression::Value(value)) => Some(value.value()),
        _ => None,
    }
}

fn byte(expr: &SpecExpression) -> Option<u8> {
    let (_, bits) = value(expr)?.written_machine()?.1.written_literal_bits()?;
    u8::try_from(bits).ok()
}

#[cfg(test)]
#[path = "../../scaling_tests/kernel/search/call_values.rs"]
mod scaling_tests;
