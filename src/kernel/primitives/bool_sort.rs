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

use super::{OldConditionTerm, Proposition, PureFunctionArgument};
use crate::kernel::SharedPureApplication;

impl SharedPureApplication {
    pub(in crate::kernel) fn map_arguments(
        &self,
        map: impl FnMut(&PureFunctionArgument) -> PureFunctionArgument,
    ) -> Self {
        Self::intern(
            self.name().to_owned(),
            self.arguments().iter().map(map).collect(),
        )
    }
}

impl super::StoredConditionTerm {
    pub fn boolean_cell_read(point: super::ProgramPoint, address: super::Address) -> Self {
        Self::nonzero_bool_word(&super::OldMachineTerm::read_named(
            point,
            address,
            super::LoadKind::UInt8,
        ))
    }

    pub(in crate::kernel) fn nonzero_bool_word(word: &super::OldMachineTerm) -> Self {
        let byte = super::MachineIntegerType::UInt8;
        let zero = super::OldMachineTerm::bool_cast(byte, OldConditionTerm::Constant(false));
        Self::from(OldConditionTerm::narrow_compare(
            byte,
            super::CompareRelation::Equal,
            word.clone(),
            zero,
        ))
        .negated()
    }

    pub(crate) fn truth_of_bool_word(word: &super::OldMachineTerm) -> Self {
        if let Some(condition) = word.bool_cast_operand() {
            return condition.clone();
        }
        if let Some(value) = word.bool_constant_value() {
            return Self::constant(value);
        }
        Self::nonzero_bool_word(word)
    }

    pub(in crate::kernel) fn bool_word_truth_claim(
        word: &super::OldMachineTerm,
        value: bool,
    ) -> Proposition {
        Self::truth_of_bool_word(word)
            .producer_view()
            .truth_claim(value)
    }
}

impl super::StoredConditionTerm {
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
    /// Rule C1: the integer value of the `Bool` `value` at format `to`,
    /// `value as to`. A constant folds to its word, 1 or 0; nothing else is
    /// read.
    pub(crate) fn bool_cast(
        to: crate::kernel::MachineIntegerType,
        value: OldConditionTerm,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        match value {
            // A constant is the word 1 or 0 at `to`'s carrier.
            OldConditionTerm::Constant(value) => {
                crate::kernel::MachineIntegerConstant::from_unsigned(to.format(), u128::from(value))
                    .and_then(|constant| to.constant_term(constant))
                    .expect("every format holds 0 and 1")
            }
            value => Self::bool_cast_raw(to, value),
        }
    }

    /// Keep a producer's written cast, including a cast of a literal.
    pub(in crate::kernel) fn bool_cast_raw(
        to: super::MachineIntegerType,
        value: OldConditionTerm,
    ) -> Self {
        Self::BoolCast {
            to,
            value: super::StoredConditionTerm::from_native_input(value),
        }
    }

    pub(crate) fn bool_cast_stored(
        to: super::MachineIntegerType,
        value: super::StoredConditionTerm,
    ) -> Self {
        if let Some(literal) = value.operand_view().constant() {
            return Self::bool_cast(to, OldConditionTerm::Constant(literal));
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

    /// Rule C1: the integer value at format `to` of the `Bool` a
    /// `ProgramValue::Bool` word carries, `b as to`. A constant word is its own
    /// value, 0 or 1 at every format; a cast is recast at `to`; and any other
    /// word reaches `Bool` by `w != 0` first ([`super::StoredConditionTerm::truth_of_bool_word`]).
    pub(crate) fn bool_word_as(to: crate::kernel::MachineIntegerType, word: &Self) -> Self {
        Self::bool_cast_stored(to, super::StoredConditionTerm::truth_of_bool_word(word))
    }

    /// The truth a `Bool` constant carrier holds: the `uint8` constant 0 or
    /// 1 (rule C1). `None` for every other term. One match on the root.
    pub(crate) fn bool_constant_value(&self) -> Option<bool> {
        match self {
            Self::Constant {
                format: crate::kernel::MachineIntegerType::UInt8,
                bits,
            } => match bits {
                0 => Some(false),
                1 => Some(true),
                _ => None,
            },
            _ => None,
        }
    }
}

impl OldConditionTerm {
    pub(crate) fn truth_claim(&self, value: bool) -> Proposition {
        Proposition::condition_is(self.clone(), value)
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
        let root = super::KernelTerm::boolean_if([
            import.stored_condition(&self),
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
        use crate::kernel::{IntegerTerm, MachineIntegerType, OldMachineTerm, ProgramValue};
        let is_zero = match value.numeric_value() {
            ProgramValue::Bool(word) => return Some(Self::truth_of_bool_word(word)),
            // Rule C1a: a cast is nonzero exactly when its `Bool` holds.
            crate::kernel::integer64_c_value!(word) if word.bool_cast_operand().is_some() => {
                return Some(word.bool_cast_operand()?.clone());
            }
            // An 8- or 16-bit integer is tested at its own format.
            narrow @ (ProgramValue::Int8(word)
            | ProgramValue::Int16(word)
            | ProgramValue::UInt8(word)
            | ProgramValue::UInt16(word)) => {
                let format = MachineIntegerType::from_program_type(narrow.program_type())?;
                OldConditionTerm::narrow_compare(
                    format,
                    crate::kernel::CompareRelation::Equal,
                    word.clone(),
                    format.constant_term(crate::kernel::MachineIntegerConstant::from_unsigned(
                        format.format(),
                        0,
                    )?)?,
                )
            }
            ProgramValue::Int32(word) | ProgramValue::UInt32(word) => {
                OldConditionTerm::equal(word.clone(), OldMachineTerm::constant(0))
            }
            ProgramValue::Int64(word) => {
                OldConditionTerm::int64_equal(word.clone(), OldMachineTerm::int64_constant(0))
            }
            ProgramValue::UInt64(word) => {
                OldConditionTerm::uint64_equal(word.clone(), OldMachineTerm::uint64_constant(0))
            }
            value @ (ProgramValue::Int128(word) | ProgramValue::UInt128(word)) => {
                let source = MachineIntegerType::from_program_type(value.program_type())?;
                OldConditionTerm::integer_equal(
                    IntegerTerm::from_machine(source, word.clone())?,
                    IntegerTerm::constant_i64(0),
                )
            }
            ProgramValue::Pointer(pointer) => {
                crate::kernel::eval::pointer_is_null_condition(pointer.address().clone())
            }
            _ => return None,
        };
        Some(Self::from(is_zero).negated())
    }
}

impl crate::kernel::ProgramValue {
    /// The `ProgramValue::Bool` carrier of the `Bool` `value`: its cast to
    /// `uint8` (rule C1), the byte a `bool` cell holds.
    pub(crate) fn of_bool(value: OldConditionTerm) -> Self {
        Self::Bool(crate::kernel::OldMachineTerm::bool_cast(
            crate::kernel::MachineIntegerType::UInt8,
            value,
        ))
    }

    /// A Boolean program binder is the byte-sized cast of its logical variable.
    pub(crate) fn bool_variable(variable: super::Variable) -> Self {
        Self::Bool(super::OldMachineTerm::BoolCast {
            to: super::MachineIntegerType::UInt8,
            value: super::StoredConditionTerm::variable(variable),
        })
    }

    pub(crate) fn of_stored_bool(value: super::StoredConditionTerm) -> Self {
        Self::Bool(super::OldMachineTerm::bool_cast_stored(
            super::MachineIntegerType::UInt8,
            value,
        ))
    }

    /// The C `bool` constant `value`: the `uint8` constant 1 or 0 (rule C1).
    pub(crate) fn bool_constant(value: bool) -> Self {
        Self::of_bool(OldConditionTerm::Constant(value))
    }

    /// The scalar value of type `program_type` whose word is `term`; `None` for a
    /// type that is not a scalar.
    pub(crate) fn from_bitvector_term(
        program_type: crate::kernel::ProgramType,
        term: crate::kernel::OldMachineTerm,
    ) -> Option<Self> {
        use crate::kernel::ProgramType;
        Some(match program_type {
            ProgramType::Bool => Self::Bool(term),
            ProgramType::Int8 => crate::kernel::int8(term),
            ProgramType::Int16 => crate::kernel::int16(term),
            ProgramType::Int32 => Self::Int32(term),
            ProgramType::UInt8 => crate::kernel::uint8(term),
            ProgramType::UInt16 => crate::kernel::uint16(term),
            ProgramType::UInt32 => crate::kernel::uint32(term),
            ProgramType::Int64 => Self::Int64(term),
            ProgramType::UInt64 => Self::UInt64(term),
            ProgramType::Int128 => Self::Int128(term),
            ProgramType::UInt128 => Self::UInt128(term),
            ProgramType::Float32 => Self::Float32(term),
            ProgramType::Float64 => Self::Float64(term),
            _ => return None,
        })
    }
}
