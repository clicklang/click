//! Click `Bool`, the logical sort (`design/machine-integers.md`, Stage 5).
//!
//! Boolean calls, conditionals, and equalities use `KernelTerm`. Their operands
//! can include written literals, variables, and machine predicates.
//!
//! - **L-If** ([`super::StoredConditionTerm::open_bool_if`]):
//!   `ConditionIs(if c { a } else { b }, t)` holds exactly when
//!   `(c and ConditionIs(a, t)) or (not c and ConditionIs(b, t))`. It is
//!   opened only on demand: by a decision of the conditional itself, which
//!   reads its condition first (`PureFactContext::decide_bool_if`), or by a
//!   proof step that asks for the split. Assuming a conditional files it as
//!   one fact; nothing expands it.
//! - **L-Eq** ([`super::KernelTerm::boolean_equal`]): `ConditionIs(a == b, true)`
//!   holds exactly when `a` and `b` have the same truth. A true one merges
//!   the two values' classes in the e-graph, which then share their truth;
//!   a false one contradicts the merge.
//! - **L-Unfold**: unfolding a
//!   `-> Bool` function's application files `application == body`.
//!
//! Soundness: these are the two-valued meaning of `if` and of logical
//! equality, and the defining equation of a total pure function, whose
//! termination is checked where it is declared. No rule here reads an
//! integer value of a `Bool`: the sort has none.

#[cfg(test)]
use super::Proposition;
use super::{PureFunctionArgument, StoredConditionTerm};
use crate::kernel::SharedPureApplication;
use crate::kernel::{KernelTerm, MachineOperandView};

impl SharedPureApplication {
    pub(in crate::kernel) fn map_arguments(
        &self,
        map: impl FnMut(&PureFunctionArgument) -> PureFunctionArgument,
    ) -> Self {
        Self::intern_declared(
            self.name().to_owned(),
            self.arguments().iter().map(map).collect(),
            self.declared().clone(),
        )
    }
}

impl super::StoredConditionTerm {
    pub fn boolean_cell_read(point: super::ProgramPoint, address: super::Address) -> Self {
        let byte = super::MachineIntegerType::UInt8;
        let read = super::KernelMemoryRead::at(point, &address)
            .selected_scalar_operand(byte, super::LoadKind::UInt8);
        Self::from_root(KernelTerm::nonzero_byte(read)).expect("byte truth is Boolean")
    }

    /// Open one Boolean conditional at the requested polarity.
    #[cfg(test)]
    pub(crate) fn open_bool_if(&self, value: bool) -> Option<Proposition> {
        let [guard, yes, no] = self.producer_view().conditional()?;
        crate::instrumentation::record_deterministic_work(1);
        let arm = |selected, branch: super::BooleanOperandView<'_>| {
            Proposition::And(
                Box::new(Proposition::condition_is(guard.stored_field(), selected)),
                Box::new(Proposition::condition_is(branch.stored_field(), value)),
            )
        };
        Some(Proposition::Or(
            Box::new(arm(true, yes)),
            Box::new(arm(false, no)),
        ))
    }
}

impl crate::kernel::OldMachineTerm {
    #[cfg(test)]
    /// Cast a native predicate to its destination integer format.
    pub(crate) fn bool_cast(
        to: crate::kernel::MachineIntegerType,
        value: StoredConditionTerm,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        Self::bool_cast_raw(to, value)
    }

    /// A Boolean literal cast to its destination integer format.
    pub(crate) fn bool_literal_word(to: super::MachineIntegerType, value: bool) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        super::MachineIntegerConstant::from_unsigned(to.format(), u128::from(value))
            .and_then(|constant| to.constant_term(constant))
            .expect("every format holds 0 and 1")
    }

    #[cfg(test)]
    /// Keep a producer's written cast, including a cast of a literal.
    pub(in crate::kernel) fn bool_cast_raw(
        to: super::MachineIntegerType,
        value: StoredConditionTerm,
    ) -> Self {
        Self::BoolCast { to, value }
    }

    #[cfg(test)]
    pub(crate) fn bool_cast_stored(
        to: super::MachineIntegerType,
        value: super::StoredConditionTerm,
    ) -> Self {
        if let Some(literal) = value.operand_view().constant() {
            return Self::bool_literal_word(to, literal);
        }
        crate::instrumentation::record_deterministic_work(1);
        Self::BoolCast { to, value }
    }

    /// The `Bool` whose integer value this term is (rule C1), or `None`.
    pub(crate) fn bool_cast_operand(&self) -> Option<&super::StoredConditionTerm> {
        match self {
            Self::BoolCast { value, .. } => Some(value),
            _ => None,
        }
    }
}

impl super::StoredConditionTerm {
    pub(crate) fn negated(self) -> Self {
        let view = self.producer_view();
        if let Some([guard, yes, no]) = view.conditional()
            && yes.constant() == Some(false)
            && no.constant() == Some(true)
        {
            return guard.stored_field();
        }
        let mut import = super::KernelTermImport::for_exact_field_inputs();
        let guard = import.stored_condition(&self);
        let root = super::KernelTerm::boolean_if([
            guard,
            super::KernelTerm::boolean_literal(false),
            super::KernelTerm::boolean_literal(true),
        ]);
        Self::from_root(root).expect("Boolean negation")
    }

    /// Integer to `Bool` (Stage 5): C's conversion of a scalar to `bool`,
    /// the test `value != 0`, or a non-null test for a pointer. It builds no
    /// node beyond the comparison's negation, and is exact for every value:
    /// `(bool)2` and `(bool)-1` are true, with no reduction anywhere. `None`
    /// for a value with no such test (a float, an abstract value).
    pub(crate) fn nonzero_test(value: &crate::kernel::ProgramValue) -> Option<Self> {
        use crate::kernel::{IntegerTerm, MachineIntegerType, ProgramValue};
        let value = value.numeric_value();
        // Rule C1a: a cast is nonzero exactly when its `Bool` holds.
        if let Some((format, word)) = value.written_integer_operand()
            && format.format().bits() <= 64
            && let Some((_, guard)) = word.boolean_conversion()
        {
            return Some(guard);
        }
        let is_zero = match value {
            ProgramValue::Bool(word) => {
                return Some(Self::from_root(word.truth()).expect("Boolean truth"));
            }
            // An 8- or 16-bit integer is tested at its own format.
            narrow @ (ProgramValue::Int8(_)
            | ProgramValue::Int16(_)
            | ProgramValue::UInt8(_)
            | ProgramValue::UInt16(_)) => {
                let (format, operand) = narrow.written_integer_operand()?;
                let zero = KernelTerm::machine_word(format, 0);
                Self::machine_compare_views(
                    format,
                    crate::kernel::CompareRelation::Equal,
                    [operand, MachineOperandView::Shared(&zero)],
                )
            }
            ProgramValue::Int32(_) | ProgramValue::UInt32(_) => {
                Self::int32_is_zero(value.written_integer_operand()?.1)
            }
            ProgramValue::Int64(word) => {
                let format = MachineIntegerType::Int64;
                let zero = KernelTerm::machine_word(format, 0);
                StoredConditionTerm::machine_compare_views(
                    format,
                    crate::kernel::CompareRelation::Equal,
                    [word.operand_root(), &zero].map(MachineOperandView::Shared),
                )
            }
            ProgramValue::UInt64(_) => {
                StoredConditionTerm::pointer_word_is_zero(value.written_integer_operand()?.1)
            }
            value @ (ProgramValue::Int128(_) | ProgramValue::UInt128(_)) => {
                let (source, word) = value.written_integer_operand()?;
                crate::kernel::IntegerComparisonOperator::Equal
                    .condition(word.observe(source)?, IntegerTerm::constant_i64(0))
            }
            ProgramValue::Pointer(pointer) => {
                crate::kernel::eval::pointer_is_null_condition(pointer.address().clone())
            }
            _ => return None,
        };
        Some(is_zero.negated())
    }
}

impl crate::kernel::ProgramValue {
    /// A Boolean program binder is the byte-sized cast of its logical variable.
    pub(crate) fn bool_variable(variable: super::Variable) -> Self {
        Self::Bool(super::RetainedBool::from_truth(
            &super::StoredConditionTerm::variable(variable),
        ))
    }

    pub(crate) fn of_stored_bool(value: super::StoredConditionTerm) -> Self {
        Self::Bool(super::RetainedBool::from_truth(&value))
    }

    /// The C `bool` constant `value`: the `uint8` constant 1 or 0 (rule C1).
    pub(crate) fn bool_constant(value: bool) -> Self {
        Self::Bool(super::RetainedBool::literal(value))
    }
}
