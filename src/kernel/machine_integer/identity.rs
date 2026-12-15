//! In-range identity: `to_integer(a op b) == to_integer(a) op to_integer(b)`
//! for a machine `+`, `-` or `*` of format `F` whose exact result lies in
//! `F`.
//!
//! The machine operation is the exact result reduced modulo `2^w` into
//! `F`: each operand's word is congruent to its value modulo `2^w`
//! (a narrow value's word is its canonical extension, congruent modulo
//! `2^32` and so modulo its own `2^w`), and `+`, `-` and `*` respect the
//! congruence. When the exact result lies in `F` it is the one element of
//! `F` in its residue class, so it is the machine result. The certificate
//! rule `integer_operation_identity` and the root-local `close()` rule check
//! this statement for the observation's format using its exact range pair.
//! The latter accepts only a written operation, without memory resolution.

use super::{Operation, definedness, range, representation};
#[cfg(test)]
use crate::kernel::MachineOperandView;
use crate::kernel::{IntegerTerm, MachineIntegerType, Proposition, SharedMachineIntegerTerm};
use num_bigint::BigInt;

/// The format of the machine `+`, `-` or `*` that `observed` reads, and
/// its exact value spelled over the operands' own observations in that
/// format. `to_integer(observed) == value` is the in-range identity once
/// `value` is bounded inside the format.
// TODO(M5): remove once callers use `mathematical_shared`.
pub(crate) fn mathematical(observed: &IntegerTerm) -> Option<(MachineIntegerType, IntegerTerm)> {
    mathematical_operation(observed).map(|(_, ty, exact)| (ty, exact))
}

/// The written operator only. Checking a known identity must not recover
/// an operation by resolving a read or walking memory history.
pub(crate) fn explicit_mathematical(
    observed: &IntegerTerm,
) -> Option<(MachineIntegerType, IntegerTerm)> {
    let IntegerTerm::Machine(machine) = observed.value_read() else {
        return None;
    };
    let ty = machine.ty();
    let (operation, [left, right]) =
        representation::view_operation(ty, machine.operand_view_preserving_casts())?;
    Some((ty, operation.exact(left.observe(ty)?, right.observe(ty)?)))
}

fn mathematical_operation(
    observed: &IntegerTerm,
) -> Option<(Operation, MachineIntegerType, IntegerTerm)> {
    // An observation of σ or a widening of the operation is read through
    // its value relation (rule W) to the operation's own observation.
    let IntegerTerm::Machine(machine) = observed.value_read() else {
        return None;
    };
    mathematical_operation_of(machine)
}

/// The machine observation a shared Integer term reads through its value
/// relation (rule W), as [`IntegerTerm::value_read`] reads a native term:
/// an observation's value reading when it has one, else the observation.
/// `None` for any other root, or a reading that is not an observation.
pub(crate) fn observed_machine_shared(
    observed: &crate::kernel::SharedIntegerTerm,
) -> Option<SharedMachineIntegerTerm> {
    let crate::kernel::IntegerNode::Machine(machine) = observed.node() else {
        return None;
    };
    match machine.value_reading() {
        None => Some(machine),
        Some(IntegerTerm::Machine(reading)) => Some(reading.clone()),
        Some(_) => None,
    }
}

/// [`mathematical`] for a shared observation, read from its root.
// Its first callers are the surface identity planners (U's next PR).
#[allow(dead_code)]
pub(crate) fn mathematical_shared(
    observed: &crate::kernel::SharedIntegerTerm,
) -> Option<(MachineIntegerType, IntegerTerm)> {
    mathematical_operation_of(&observed_machine_shared(observed)?).map(|(_, ty, exact)| (ty, exact))
}

fn mathematical_operation_of(
    machine: &SharedMachineIntegerTerm,
) -> Option<(Operation, MachineIntegerType, IntegerTerm)> {
    let ty = machine.ty();
    // An explicit operation's identity refers to its actual operands. Only
    // an observation of a stored read needs the read-over-write adapter;
    // recursively expanding an explicit operation changes the identity the
    // source expression asks for.
    let view = machine.operand_view_preserving_casts();
    if let Some((operation, [left, right])) = representation::view_operation(ty, view) {
        return Some((
            operation,
            ty,
            operation.exact(left.observe(ty)?, right.observe(ty)?),
        ));
    }
    // A written conversion is never the selected load. In particular,
    // asking for its read source would build the compatibility cast leaf.
    if let crate::kernel::MachineOperandView::Shared(term) = view
        && matches!(
            term.node(),
            crate::kernel::KernelTermNode::MachineCast { .. }
                | crate::kernel::KernelTermNode::IntegerToMachine { .. }
                | crate::kernel::KernelTermNode::BoolCast { .. }
        )
    {
        return None;
    }
    crate::kernel::eval::with_read_over_write_operand(view, |resolved| {
        let (operation, [left, right]) = representation::view_operation(ty, resolved)?;
        Some((
            operation,
            ty,
            operation.exact(left.observe(ty)?, right.observe(ty)?),
        ))
    })
}

/// Whether `stated` is the exact value `value` of an operation
/// ([`mathematical`]) up to the value relations of its operands' observations
/// (rule W): the same operation over operands with one value reading each,
/// `to_integer(tag) + to_integer(p0 as uint32)` for the observation of
/// `tag + p0` at `uint32`. O(1): one root match and two readings per side.
// TODO(M5): remove once its callers use `same_exact_value_shared`.
pub(crate) fn same_exact_value(value: &IntegerTerm, stated: &IntegerTerm) -> bool {
    if value == stated {
        return true;
    }
    match (Operation::of_exact(value), Operation::of_exact(stated)) {
        (Some((operation, left, right)), Some((stated_operation, stated_left, stated_right))) => {
            operation == stated_operation
                && left.value_read() == stated_left.value_read()
                && right.value_read() == stated_right.value_read()
        }
        _ => false,
    }
}

/// [`same_exact_value`] over shared terms: the same node, or the same
/// operation over operands with one value reading each. O(1): one root
/// match and two readings per side.
pub(crate) fn same_exact_value_shared(
    value: &crate::kernel::SharedIntegerTerm,
    stated: &crate::kernel::SharedIntegerTerm,
) -> bool {
    if value.same_node(stated) {
        return true;
    }
    match (Operation::of_shared(value), Operation::of_shared(stated)) {
        (Some((operation, left, right)), Some((stated_operation, stated_left, stated_right))) => {
            operation == stated_operation
                && left
                    .value_reading_or_self()
                    .same_node(&stated_left.value_reading_or_self())
                && right
                    .value_reading_or_self()
                    .same_node(&stated_right.value_reading_or_self())
        }
        _ => false,
    }
}

/// [`mathematical`] for `+` and `-` only: the operations whose identity
/// the comparison readings and the surface's identity planner spell.
pub(crate) fn additive_mathematical(
    observed: &IntegerTerm,
) -> Option<(MachineIntegerType, IntegerTerm)> {
    let (op, ty, exact) = mathematical_operation(observed)?;
    matches!(op, Operation::Add | Operation::Subtract).then_some((ty, exact))
}

/// One endpoint of a format's range that the exact value of a machine
/// `+` or `-` must respect for the operation to equal that value: `exact
/// >= bound` when `lower`, else `exact <= bound`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IntegerOperationRangeBound {
    pub(crate) exact: crate::kernel::SharedIntegerTerm,
    pub(crate) bound: BigInt,
    pub(crate) lower: bool,
}

impl IntegerOperationRangeBound {
    /// Ordinary spellings of this bound. Legacy overflow evidence is selected
    /// through `overflow_query`, retaining its exact source rather than
    /// manufacturing a boxed predicate as a lookup key.
    pub(crate) fn stating_facts(&self) -> Vec<Proposition> {
        let bound: crate::kernel::SharedIntegerTerm =
            IntegerTerm::constant(self.bound.clone()).into();
        let forms = if self.lower {
            [
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .shared_condition(self.exact.clone(), bound.clone()),
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .shared_condition(bound, self.exact.clone()),
            ]
        } else {
            [
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .shared_condition(self.exact.clone(), bound.clone()),
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .shared_condition(bound, self.exact.clone()),
            ]
        };
        let mut facts = forms
            .into_iter()
            .map(|form| Proposition::condition_is(form, true))
            .collect::<Vec<_>>();
        // 0 <= (x - y) is exactly y <= x. Retain a comparison view
        // when both observations have the same format, so a direct machine
        // bound can certify subtraction without a difference-graph walk.
        if self.lower
            && self.bound == BigInt::from(0)
            && let crate::kernel::IntegerNode::Binary(
                crate::kernel::KernelIntegerOperator::Subtract,
                left,
                right,
            ) = self.exact.node()
            && let (Some(left), Some(right)) = (left.machine(), right.machine())
            && left.ty() == right.ty()
        {
            use super::comparison::{ComparisonOperand, NativeComparisonView};
            facts.push(
                NativeComparisonView {
                    format: left.ty(),
                    relation: super::Relation::LessEqual,
                    operands: [
                        ComparisonOperand::Observation(right.clone()),
                        ComparisonOperand::Observation(left.clone()),
                    ],
                }
                .integer_proposition(),
            );
        }
        facts
    }
    pub(crate) fn overflow_query(&self) -> Option<definedness::OverflowQueryView> {
        self.stating_facts().iter().find_map(|fact| {
            definedness::overflow_query_of_integer_bound(fact, definedness::defined_formats())
        })
    }
}

// TODO(M5-delete): remove when the shared-prefix scaling test supplies roots.
#[cfg(test)]
pub(crate) fn machine_operation_of_integer_value(
    exact: &IntegerTerm,
    ty: MachineIntegerType,
) -> Option<(IntegerTerm, Vec<IntegerOperationRangeBound>)> {
    let (observed, bounds) = machine_operation_of_integer_value_shared(&exact.clone().into(), ty)?;
    let crate::kernel::IntegerNode::Machine(word) = observed.node() else {
        unreachable!("an operation observation")
    };
    Some((IntegerTerm::Machine(word.clone()), bounds))
}

/// Recover the machine addition or subtraction at `ty` whose mathematical
/// value is `exact`. Read each operand through its own value relation and
/// keep only the bounds its range does not imply. For instance, the range
/// of `uint32 b` already puts `4294967295 - to_integer(b)` in `uint32`.
/// The forward map must give back the same operation and operand readings.
pub(crate) fn machine_operation_of_integer_value_shared(
    exact: &crate::kernel::SharedIntegerTerm,
    ty: MachineIntegerType,
) -> Option<(
    crate::kernel::SharedIntegerTerm,
    Vec<IntegerOperationRangeBound>,
)> {
    use crate::kernel::{IntegerNode, SharedIntegerTerm};
    let (operation, left, right) = match Operation::of_shared(exact)? {
        found @ (Operation::Add | Operation::Subtract, _, _) => found,
        (Operation::Multiply, _, _) => return None,
    };
    let operand = |side: &SharedIntegerTerm| -> Option<(SharedMachineIntegerTerm, BigInt, BigInt)> {
        if let IntegerNode::Constant(value) = side.node() {
            return Some((
                SharedMachineIntegerTerm::literal(
                    ty,
                    crate::kernel::MachineIntegerConstant::from_integer(ty.format(), value)?.bits(),
                ),
                value.clone(),
                value.clone(),
            ));
        }
        let machine = observed_machine_shared(side)?;
        if machine.ty() == ty {
            let (low, high) = range::range(ty);
            return Some((machine, low, high));
        }
        let (low, high) = range::range(machine.ty());
        let reading = IntegerTerm::Machine(machine.clone());
        if machine.ty().format().bits() == ty.format().bits()
            && machine
                .operand_view_preserving_casts()
                .observe(ty)
                .is_some_and(|observed| *observed.value_read() == reading)
        {
            return Some((
                machine.operand_view_preserving_casts().retain(ty),
                low,
                high,
            ));
        }
        let widened = machine.cast_operand(ty);
        widened
            .operand_view_preserving_casts()
            .observe(ty)
            .filter(|observed| *observed.value_read() == reading)?;
        Some((widened, low, high))
    };
    let (left_word, left_low, left_high) = operand(&left)?;
    let (right_word, right_low, right_high) = operand(&right)?;
    let observed = representation::operation_observation(ty, operation, &left_word, &right_word)?;
    let (read_ty, value) = mathematical(&observed)?;
    if read_ty != ty || !same_exact_value_shared(&value.into(), exact) {
        return None;
    }
    let (low, high) = if operation == Operation::Subtract {
        (left_low - right_high, left_high - right_low)
    } else {
        (left_low + right_low, left_high + right_high)
    };
    let (minimum, maximum) = range::range(ty);
    let mut bounds = Vec::new();
    if low < minimum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.clone(),
            bound: minimum,
            lower: true,
        });
    }
    if high > maximum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.clone(),
            bound: maximum,
            lower: false,
        });
    }
    Some((observed.into(), bounds))
}

#[test]
fn explicit_operation_identity_keeps_its_read_operands() {
    use crate::kernel::{Address, LoadKind, MachineBinaryOp, SymbolicMemory, Variable};
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    use crate::kernel::test_terms::{
        binary, canonical_load, int32_literal, int32_value, int32_var,
    };
    let x = int32_var(Variable(989_773));
    let y = int32_var(Variable(989_774));
    let address = Address::symbolic(Variable(989_775));
    let stored = binary(format, MachineBinaryOp::Add, x.clone(), int32_literal(1));
    let memory = SymbolicMemory::new().store(address.clone(), int32_value(stored));
    let read = canonical_load(
        crate::kernel::intern_memory_ref(&memory),
        &address,
        LoadKind::Int32,
    );
    let observe =
        |value| IntegerTerm::from_machine(format, MachineOperandView::Shared(&value)).unwrap();
    let sum = observe(binary(
        format,
        MachineBinaryOp::Add,
        read.clone(),
        y.clone(),
    ));
    assert_eq!(
        mathematical(&sum),
        Some((format, IntegerTerm::add(observe(read.clone()), observe(y))))
    );
    assert_eq!(
        mathematical(&observe(read)),
        Some((
            format,
            IntegerTerm::add(observe(x), IntegerTerm::constant(1.into()))
        ))
    );
}

#[test]
fn inverse_operation_mapping_preserves_constant_operation_structure() {
    use crate::kernel::{KernelTermExport, SharedIntegerTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let exports = KernelTermExport::machine_export_count();
    for ty in super::FORMATS {
        let format = ty.format();
        let (low, high) = format.bounds();
        let fits = |value: i64| {
            let n = BigInt::from(value);
            low <= n && n <= high
        };
        for a in [-128, -1, 0, 1, 127, 255] {
            for b in [-1, 0, 1] {
                for operation in [Operation::Add, Operation::Subtract] {
                    let exact: SharedIntegerTerm = operation
                        .exact(IntegerTerm::constant_i64(a), IntegerTerm::constant_i64(b))
                        .into();
                    let mapped = machine_operation_of_integer_value_shared(&exact, ty);
                    if format.bits() == 128 || !fits(a) || !fits(b) {
                        assert!(mapped.is_none(), "{ty:?} {exact:?}");
                        continue;
                    }
                    let (observed, bounds) = mapped.expect("representable operand pair");
                    let (read_ty, reading) = mathematical_shared(&observed).unwrap();
                    assert_eq!(read_ty, ty);
                    assert!(same_exact_value_shared(&reading.into(), &exact));
                    let value = if operation == Operation::Add {
                        a + b
                    } else {
                        a - b
                    };
                    if fits(value) {
                        assert!(bounds.is_empty());
                    } else {
                        let lower = BigInt::from(value) < low;
                        assert_eq!(
                            bounds,
                            [IntegerOperationRangeBound {
                                exact,
                                lower,
                                bound: if lower { low.clone() } else { high.clone() },
                            }]
                        );
                    }
                }
            }
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn shared_operation_bounds_keep_written_overflow_authority_without_export() {
    use crate::kernel::{
        OverflowOperation, PureFactContext, StoredConditionTerm, Variable, test_terms as t,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let written = t::int32_add(
        t::int32_var(Variable(989798)),
        t::int32_var(Variable(989799)),
    );
    let operand = SharedMachineIntegerTerm::from_shared(format, written.clone()).unwrap();
    let bound = IntegerOperationRangeBound {
        exact: Operation::Add
            .exact(
                IntegerTerm::Machine(operand.clone()),
                IntegerTerm::constant(2.into()),
            )
            .into(),
        bound: i32::MAX.into(),
        lower: false,
    };
    let source = Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [&written, &t::int32_literal(2)].map(MachineOperandView::Shared),
        ),
        false,
    );
    let parent = PureFactContext::new();
    let child = parent.clone().assume_proposition(source.clone());
    assert!(child.knows_operation_range_bound(&bound));
    assert!(!parent.knows_operation_range_bound(&bound));
    assert!(!operand.has_boxed_operand());
}
