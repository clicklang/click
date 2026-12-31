use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::MachineCastSpelling;

use crate::kernel::effective_type::CAccessClass;
use crate::kernel::primitives::float_conversion::{
    float32_to_integer_value, float64_to_integer_value, integer_to_float32_bits,
    integer_to_float64_bits,
};

/// C's conversion of an integer to a floating type, built as its retained
/// `c_<source>_to_<float>` node. A literal operand is rounded to the nearest
/// representable value here, as the written conversion's constant folding
/// does; any other operand keeps its own root.
fn integer_to_float_value(value: ProgramValue, target_type: ProgramType) -> Option<ProgramValue> {
    let format = KernelFloatType::from_program_type(target_type)?;
    let source = value.program_type();
    let (integer, operand) = value.written_integer_operand()?;
    if integer.bits() > 64 {
        return None;
    }
    if operand.written_literal_bits().is_some()
        && let Some((negative, magnitude)) =
            crate::kernel::primitives::float_conversion::integer_constant_as_sign_magnitude(&value)
    {
        let bits = match format {
            KernelFloatType::Float32 => u64::from(integer_to_float32_bits(negative, magnitude)),
            KernelFloatType::Float64 => integer_to_float64_bits(negative, magnitude),
        };
        return Some(format.retain(format.literal_from_bits(bits)));
    }
    let root = KernelTerm::retained_machine_operand(integer, operand);
    Some(format.retain(KernelTerm::float_convert(format, source, root).ok()?))
}

fn add_float_to_integer_obligations(
    operand: &KernelTerm,
    source_type: ProgramType,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<()> {
    let (signed, bits) = match target_type {
        ProgramType::Int8 => (true, 8),
        ProgramType::Int16 => (true, 16),
        ProgramType::Int32 => (true, 32),
        ProgramType::Int64 => (true, 64),
        ProgramType::UInt8 => (false, 8),
        ProgramType::UInt16 => (false, 16),
        ProgramType::UInt32 => (false, 32),
        ProgramType::UInt64 => (false, 64),
        _ => return None,
    };
    let format = KernelFloatType::from_program_type(source_type)?;
    let precision = match format {
        KernelFloatType::Float32 => f32::MANTISSA_DIGITS,
        KernelFloatType::Float64 => f64::MANTISSA_DIGITS,
    };
    // Concrete casts were evaluated before requesting these symbolic bounds.
    // Both ordered comparisons exclude NaN and keep the cast operand on the left.
    let bound = |magnitude, negative, operator| {
        let cutoff = match format {
            KernelFloatType::Float32 => u64::from(integer_to_float32_bits(negative, magnitude)),
            KernelFloatType::Float64 => integer_to_float64_bits(negative, magnitude),
        };
        let root = KernelTerm::float_compare(
            format,
            operator,
            [operand.clone(), format.literal_from_bits(cutoff)],
        )
        .expect("cast bound operands have the source float type");
        Proposition::condition_is(
            StoredConditionTerm::from_root(root).expect("float comparison"),
            true,
        )
    };

    let retain = retains_written_statement_domains(assumptions);
    let mut require = |goal| {
        if retain {
            let mut obligation = ProofObligation::verification_condition(goal)
                .with_context("float-to-integer cast requires a representable result")
                .with_statement_entry_required(true);
            obligation.float_to_integer_bound = true;
            obligations.push(obligation);
            Some(())
        } else {
            add_proof_obligation(obligations, assumptions, goal)
        }
    };
    let minimum_magnitude = if signed { 1u128 << (bits - 1) } else { 0 };
    // Truncation admits values strictly above MIN - 1. If MIN - 1 is
    // unrepresentable, MIN is the next float above that threshold.
    let lower = if minimum_magnitude < (1u128 << precision) {
        // An exact premise at the stronger integral bound also proves this
        // side of the range. Look up just that bound, including +0 for unsigned.
        let integral_bound = bound(minimum_magnitude, signed, ComparisonOperator::GreaterEqual);
        if !retain && assumptions.proves_exact(&integral_bound) {
            None
        } else {
            Some(bound(
                minimum_magnitude + 1,
                true,
                ComparisonOperator::GreaterThan,
            ))
        }
    } else {
        Some(bound(
            minimum_magnitude,
            true,
            ComparisonOperator::GreaterEqual,
        ))
    };
    if let Some(lower) = lower {
        require(lower)?;
    }

    let upper_magnitude = 1u128 << if signed { bits - 1 } else { bits };
    require(bound(upper_magnitude, false, ComparisonOperator::LessThan))
}

fn float_to_integer_conversion_value(
    value: &KernelTerm,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let source_type = crate::kernel::FloatOperandView::from_shared(value)?
        .format()
        .program_type();
    let format = MachineIntegerType::from_program_type(target_type)?;
    let root = KernelTerm::numeric_float_convert(target_type, source_type, value.clone()).ok()?;
    let converted = crate::kernel::wrap_machine_root(format, &root)?;
    add_float_to_integer_obligations(value, source_type, target_type, obligations, assumptions)?;
    Some(converted)
}

thread_local! {
    /// How many specification-fragment evaluations enclose the current read.
    static SPECIFICATION_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// How many evaluations of a specification's C operands, such as a
    /// resource argument, enclose the current read.
    static SPECIFICATION_ACCESSES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Marks the reads made while it lives as specification reads. A
/// specification names values the program produced; reading one states
/// nothing new about it, so it files no range and gains no guard. Its reads
/// are also specification accesses ([`SpecificationAccessScope`]).
pub(in crate::kernel) struct SpecificationReadScope(SpecificationAccessScope);

impl SpecificationReadScope {
    pub(in crate::kernel) fn is_active() -> bool {
        SPECIFICATION_READS.with(|depth| depth.get() > 0)
    }

    pub(in crate::kernel) fn enter() -> Self {
        SPECIFICATION_READS.with(|depth| depth.set(depth.get() + 1));
        Self(SpecificationAccessScope::enter())
    }
}

impl Drop for SpecificationReadScope {
    fn drop(&mut self) {
        SPECIFICATION_READS.with(|depth| depth.set(depth.get() - 1));
    }
}

/// Marks the reads made while it lives as a specification's, such as the
/// reads of a resource argument or a contract's memory operand. Only C
/// accesses carry an access type: a specification reads memory as a value,
/// so the strict-aliasing check does not apply to it
/// (`design/effective-types.md`). The C program's own accesses are checked
/// where it makes them.
pub(in crate::kernel) struct SpecificationAccessScope(());

impl SpecificationAccessScope {
    pub(in crate::kernel) fn enter() -> Self {
        SPECIFICATION_ACCESSES.with(|depth| depth.set(depth.get() + 1));
        Self(())
    }

    pub(in crate::kernel) fn is_active() -> bool {
        SPECIFICATION_ACCESSES.with(|depth| depth.get() > 0)
    }
}

impl Drop for SpecificationAccessScope {
    fn drop(&mut self) {
        SPECIFICATION_ACCESSES.with(|depth| depth.set(depth.get() - 1));
    }
}

thread_local! {
    /// How many Rust `Bool` values (decision D5) enclose the current
    /// evaluation.
    static CONDITION_VALUES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Marks the evaluation of a Rust `Bool` value's operand (Stage 5, decision
/// D5): while it lives, a comparison, `!` or connective of simple operands
/// is the `Bool` it tests, carried as its cast `c as int32` (rule C1), the
/// same 1 or 0 C's operator yields, with no path split.
pub(in crate::kernel) struct ConditionValueScope(());

impl ConditionValueScope {
    pub(in crate::kernel) fn enter() -> Self {
        CONDITION_VALUES.with(|depth| depth.set(depth.get() + 1));
        Self(())
    }

    pub(in crate::kernel) fn is_active() -> bool {
        CONDITION_VALUES.with(|depth| depth.get() > 0)
    }
}

impl Drop for ConditionValueScope {
    fn drop(&mut self) {
        CONDITION_VALUES.with(|depth| depth.set(depth.get() - 1));
    }
}

thread_local! {
    static KEEP_WORD_REPRESENTATION: std::cell::Cell<bool> = const { std::cell::Cell::new(true) };
}

/// Publishing resource facts can observe a word numerically without recovering
/// a discarded carrier. Value checks retain whole values; an explicit pointer
/// cast restores that demand inside a numeric observation.
pub(in crate::kernel) struct WordRepresentationScope(bool);

impl WordRepresentationScope {
    pub(in crate::kernel) fn enter(keep: bool) -> Self {
        Self(KEEP_WORD_REPRESENTATION.with(|value| value.replace(keep)))
    }

    pub(in crate::kernel) fn keeps_representation() -> bool {
        KEEP_WORD_REPRESENTATION.with(std::cell::Cell::get)
    }
}

impl Drop for WordRepresentationScope {
    fn drop(&mut self) {
        KEEP_WORD_REPRESENTATION.with(|value| value.set(self.0));
    }
}

/// Files the range of a `Bool`'s cast where the value is produced, as
/// certified path facts (rule C1b). An 8- or 16-bit value is a value of its
/// own format, whose range is the format's, so nothing is filed for it.
///
/// The range is a consequence, not a premise: every producer of a narrow
/// value already established it (a conversion, which lands in the range, a
/// load of the narrow kind, a callee's return conversion), so the step's theorem
/// concludes it and no reader of the step owes a derivation of it. Being
/// public, it reaches every check that reads path facts -- a prerequisite
/// left to the proof, the owned-footprint check of a store. A range the
/// context already holds exactly is not refiled. Constructing this consequence
/// never asks the general condition solver to establish it again.
pub(in crate::kernel) fn add_narrow_integer_range_execution_pure_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    value: &ProgramValue,
) {
    add_bool_cast_range_facts(facts, assumptions, || {
        crate::kernel::program_bool_cast_range_facts(value)
    });
}

fn add_bool_cast_range_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    range: impl FnOnce() -> Option<Vec<Proposition>>,
) {
    if SPECIFICATION_READS.with(|depth| depth.get() > 0) {
        return;
    }
    let Some(range_facts) = range() else {
        return;
    };
    for proposition in range_facts {
        if assumptions.proves_exact(&proposition)
            || facts.iter().any(|fact| fact.proposition() == &proposition)
        {
            continue;
        }
        facts.push(ExecutionPureFact::certified(proposition));
    }
}

/// C's integer promotion and usual arithmetic conversions: `value` read at
/// `destination`, the operation's format (`int32`, `uint32`, `int64` or
/// `uint64`, chosen by `conversion::usual_arithmetic_format`), as the
/// conversion table builds it. A narrow value widened into 32 bits is the
/// table's cast, whose word is its operand's (rule K8). A `_Bool` value,
/// which is no machine format yet (Stage 5 of `design/machine-integers.md`),
/// keeps its 0-or-1 word, extended at 64 bits. `None` for a value C does
/// not convert so: one `destination` neither contains nor reads modulo
/// 2^N as an unsigned type at least as wide, a 128-bit value, a pointer or
/// a float.
pub(in crate::kernel) fn promote_program_path_root(
    value: &ProgramValue,
    destination: MachineIntegerType,
) -> Option<KernelTerm> {
    let value = value.numeric_value();
    if matches!(value, ProgramValue::Bool(_)) {
        if !matches!(destination.bits(), 32 | 64) {
            return None;
        }
    } else {
        let (source, _) = value.written_integer_operand()?;
        if source.bits() > 64
            || !(destination.contains(source)
                || (!destination.is_signed() && source.bits() <= destination.bits()))
        {
            return None;
        }
    }
    crate::kernel::spec::execution_machine_cast(
        &ExecutionValue::Native(value.clone()),
        destination,
        IntegerCastMode::CConversion,
    )
}

/// A C integer conversion between machine types of at most 64 bits, by the
/// conversion table. One that can change the value into a signed type, or
/// into an 8- or 16-bit one, is the narrowing [`narrow_integer`] builds,
/// where a specification's conversion owes its range; every other is the
/// table's term (σ, a widening, the low word of a 64-bit value). A widening
/// between two narrow formats reuses the word and is not built here.
fn convert_program_integer(
    value: ProgramValue,
    target: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let source = MachineIntegerType::from_program_type(value.program_type())?;
    let destination = MachineIntegerType::from_program_type(target)?;
    let sign_cast = source.bits() == 32 && destination.bits() == 32;
    if !destination.contains(source)
        && (destination.bits() < 32 || (destination.is_signed() && !sign_cast))
    {
        return narrow_integer(value, target, conversion, obligations, assumptions);
    }
    checked_c_integer_value(&value, source, destination)
}

fn checked_c_integer_value(
    value: &ProgramValue,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> Option<ProgramValue> {
    if source == destination {
        return Some(value.clone());
    }
    let converted = crate::kernel::spec::execution_machine_cast(
        &ExecutionValue::Native(value.clone()),
        destination,
        IntegerCastMode::CConversion,
    )?;
    if destination == MachineIntegerType::UInt64 {
        return crate::kernel::RetainedUInt64::from_operator_result(converted)
            .ok()
            .map(ProgramValue::UInt64);
    }
    crate::kernel::wrap_machine_root(destination, &converted)
}

/// The rule an integer conversion to a narrower type, or to the other
/// signedness of its width, follows.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum IntegerConversion {
    /// C's conversion as GCC and Clang compile it, implicit or written: the
    /// value modulo 2^N of the destination width, owing nothing.
    Modular,
    /// A specification's conversion: it owes the destination's range in the
    /// source's own type, and within that range is the source's value. A
    /// constant outside the range is refused.
    Checked,
}

impl IntegerConversion {
    /// The conversion table's policy (`machine_integer::conversion`).
    pub(in crate::kernel) fn policy(
        self,
    ) -> crate::kernel::machine_integer::conversion::ConversionPolicy {
        use crate::kernel::machine_integer::conversion::ConversionPolicy;
        match self {
            Self::Modular => ConversionPolicy::Modular,
            Self::Checked => ConversionPolicy::Checked,
        }
    }
}

/// Converts a C value at an implicit conversion boundary, by C's rule.
pub(in crate::kernel) fn coerce_program_value_to_type(
    value: ProgramValue,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    coerce_program_value_to_type_as(
        value,
        target_type,
        IntegerConversion::Modular,
        obligations,
        assumptions,
    )
}

pub(in crate::kernel) fn coerce_program_value_to_type_as(
    value: ProgramValue,
    target_type: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    // Assignment and argument binding preserve complete, unchanged words.
    // Every other numeric conversion starts from a mathematical observation.
    if matches!(value, ProgramValue::PointerInteger(_)) && value.program_type() == target_type {
        return Some(value);
    }
    let value = value.numeric_value().clone();
    // Integer to `Bool` (Stage 5) is the test `value != 0`, exact at every
    // width: no value is reduced before it is tested.
    if target_type == ProgramType::Bool
        && matches!(
            value.program_type(),
            ProgramType::Int128 | ProgramType::UInt128
        )
    {
        return crate::kernel::StoredConditionTerm::nonzero_test(&value)
            .map(ProgramValue::of_stored_bool);
    }
    if matches!(
        value.program_type(),
        ProgramType::Int128 | ProgramType::UInt128
    ) || matches!(target_type, ProgramType::Int128 | ProgramType::UInt128)
    {
        let destination = MachineIntegerType::from_program_type(target_type)?;
        // Rule C1: a `Bool` widened to 128 bits is its cast, 1 or 0.
        if let ProgramValue::Bool(word) = &value {
            let destination = MachineIntegerType::from_program_type(target_type)?;
            return machine_root_value(KernelTerm::boolean_cast(destination, word.truth()));
        }
        let source = MachineIntegerType::from_program_type(value.program_type())?;
        // C's conversion is modulo 2^N for a signed destination too; a
        // specification's owes the signed range. An unsigned destination is
        // modulo 2^N under both (the conversion table's policy column).
        if crate::kernel::machine_integer::conversion::lower(
            source,
            destination,
            conversion.policy(),
        )
        .owes_range
        {
            let observed = crate::kernel::SharedIntegerTerm::from(IntegerTerm::from_machine(
                source,
                crate::kernel::spec::program_value_bitvector_input(&value)?,
            )?);
            let (min, max) = destination.bounds();
            use crate::kernel::IntegerComparisonOperator::{GreaterEqual, LessEqual};
            for (operator, limit, context) in [
                (GreaterEqual, min, "signed narrowing lower bound"),
                (LessEqual, max, "signed narrowing upper bound"),
            ] {
                let condition =
                    operator.written_lookup(&observed, &IntegerTerm::constant(limit).into());
                add_narrowing_bound_obligation(obligations, assumptions, condition, context)?;
            }
        }
        return crate::kernel::machine_integer::conversion::convert_value(value, destination);
    }
    if let Some(value) = coerce_program_null_pointer_constant(value.clone(), target_type) {
        return Some(value);
    }

    if matches!(
        target_type,
        ProgramType::Pointer(interned!(ProgramType::Function(_)))
    ) && let ProgramValue::Pointer(pointer) = &value
        && pointer.program_type() == target_type
    {
        return Some(value);
    }

    // A direct function address starts with the intentionally untyped
    // unspecified signature marker. Call arguments retag it from the declared
    // parameter type before binding; typed stores need the same destination
    // context so a callback field can be initialized without weakening
    // already-typed function-pointer compatibility checks.
    if let (
        ProgramType::Pointer(interned!(ProgramType::Function(_))),
        ProgramValue::Pointer(pointer),
    ) = (target_type, &value)
        && pointer.base.is_function()
        && pointer.program_type() == ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr()
    {
        return Some(ProgramValue::typed_pointer(
            pointer.address().clone(),
            target_type,
        ));
    }

    match (target_type, value) {
        (ProgramType::Bool, ProgramValue::Bool(value)) => Some(ProgramValue::Bool(value)),
        // Integer to `Bool` (Stage 5): the test `value != 0`, or a non-null
        // test for a pointer.
        (
            ProgramType::Bool,
            value @ (crate::kernel::integer64_c_value!(_) | ProgramValue::Pointer(_)),
        ) => crate::kernel::StoredConditionTerm::nonzero_test(&value)
            .map(ProgramValue::of_stored_bool),
        // Rule C1: a `Bool` read as an integer is its cast at the target's
        // format, 1 when it holds and 0 otherwise.
        (target, ProgramValue::Bool(word)) if target.is_integer_up_to_64_bits() => {
            if target == ProgramType::UInt64 {
                return RetainedUInt64::from_boolean(&word).map(ProgramValue::UInt64);
            }
            machine_root_value(KernelTerm::boolean_cast(
                MachineIntegerType::from_program_type(target)?,
                word.truth(),
            ))
        }
        // C's widening between narrow formats is a conversion node of the
        // destination's width, as the source writes it.
        (ProgramType::Int16, ProgramValue::Int8(value)) => {
            machine_root_value(KernelTerm::machine_cast_folded(
                crate::kernel::MachineCastSpelling::Generic,
                MachineIntegerType::Int8,
                MachineIntegerType::Int16,
                value.operand_view(),
            ))
        }
        (ProgramType::Int16, ProgramValue::UInt8(value)) => {
            machine_root_value(KernelTerm::machine_cast_folded(
                crate::kernel::MachineCastSpelling::Generic,
                MachineIntegerType::UInt8,
                MachineIntegerType::Int16,
                value.operand_view(),
            ))
        }
        (ProgramType::UInt16, ProgramValue::UInt8(value)) => {
            machine_root_value(KernelTerm::machine_cast_folded(
                crate::kernel::MachineCastSpelling::Generic,
                MachineIntegerType::UInt8,
                MachineIntegerType::UInt16,
                value.operand_view(),
            ))
        }
        (target, value @ crate::kernel::integer64_c_value!(_))
            if target.is_integer_up_to_64_bits() =>
        {
            convert_program_integer(value, target, conversion, obligations, assumptions)
        }
        (ProgramType::Float32, ProgramValue::Float32(value)) => Some(ProgramValue::Float32(value)),
        (ProgramType::Float32, ProgramValue::Float64(value)) => {
            let format = crate::kernel::KernelFloatType::Float32;
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                use crate::kernel::primitives::float_conversion::float64_to_float32_bits;
                return Some(
                    format
                        .retain(format.literal_from_bits(u64::from(float64_to_float32_bits(bits)))),
                );
            }
            let converted =
                KernelTerm::float_convert(format, ProgramType::Float64, value.root().clone())
                    .ok()?;
            Some(format.retain(converted))
        }
        (ProgramType::Float64, ProgramValue::Float64(value)) => Some(ProgramValue::Float64(value)),
        (ProgramType::Float64, ProgramValue::Float32(value)) => {
            let format = crate::kernel::KernelFloatType::Float64;
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                use crate::kernel::primitives::float_conversion::float32_to_float64_bits;
                return Some(
                    format.retain(format.literal_from_bits(float32_to_float64_bits(bits as u32))),
                );
            }
            let converted =
                KernelTerm::float_convert(format, ProgramType::Float32, value.root().clone())
                    .ok()?;
            Some(format.retain(converted))
        }
        (
            target @ (ProgramType::Float32 | ProgramType::Float64),
            value @ (crate::kernel::integer64_c_value!(_)),
        ) => integer_to_float_value(value, target),
        (target, ProgramValue::Float32(value)) if target.is_integer_up_to_64_bits() => {
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                float32_to_integer_value(bits as u32, target)
            } else {
                float_to_integer_conversion_value(value.root(), target, obligations, assumptions)
            }
        }
        (target, ProgramValue::Float64(value)) if target.is_integer_up_to_64_bits() => {
            if let Some(bits) =
                crate::kernel::FloatOperandView::Shared(value.root()).constant_bits()
            {
                float64_to_integer_value(bits, target)
            } else {
                float_to_integer_conversion_value(value.root(), target, obligations, assumptions)
            }
        }
        _ => None,
    }
}

/// The program value of a machine integer root at its own format.
fn machine_root_value(root: KernelTerm) -> Option<ProgramValue> {
    ProgramValue::from_narrow_root(&root)
        .or_else(|| ProgramValue::from_word32_root(&root))
        .or_else(|| ProgramValue::from_wide_root(&root))
        .or_else(|| match root.ty() {
            KernelType::Program(ProgramType::Int64) => {
                crate::kernel::RetainedInt64::from_exact_root(&root).map(ProgramValue::Int64)
            }
            KernelType::Program(ProgramType::UInt64) => {
                crate::kernel::RetainedUInt64::from_exact_root(&root).map(ProgramValue::UInt64)
            }
            _ => None,
        })
}

/// Converts an integer into a narrower type, or between the two
/// signednesses of one width.
///
/// C's conversion ([`IntegerConversion::Modular`]) is what GCC and Clang do
/// on every target Click models: the destination's value congruent to the
/// source's modulo 2^N (C11 6.3.1.3p2 for an unsigned destination, GCC's
/// documented implementation-defined choice for a signed one). It owes
/// nothing. Into a one- or two-byte type the result is the typed conversion
/// node, never a re-tagged carrier, so a value outside the destination range
/// cannot masquerade as one inside it. Inside that range the node denotes
/// its operand: the reasoning layer replaces it by the operand's carrier
/// once the context proves the range (`narrowed_cast_identity`), in search
/// and checker alike. Converting an unsigned byte to a signed byte keeps
/// its eight bits. Direct signed and unsigned loads have distinct names.
/// Into `int32` the low word already is the value modulo 2^32, and into
/// `int64` the same 64 bits read as signed.
///
/// A specification's conversion ([`IntegerConversion::Checked`]) files the
/// same range conditions as obligations. Its result is the same conversion
/// node, and its caller files the node's identity with its operand, which
/// holds exactly where those obligations do.
fn narrow_integer(
    value: ProgramValue,
    target: ProgramType,
    policy: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    let source = MachineIntegerType::from_program_type(value.program_type())?;
    let destination = MachineIntegerType::from_program_type(target)?;
    let (_, operand) = value.written_integer_operand()?;
    use crate::kernel::machine_integer::conversion;
    // The conversion table says what this conversion owes; its term is the
    // table's whatever the policy.
    let checked = conversion::lower(source, destination, policy.policy()).owes_range;
    let written_bound = |format, relation, right: KernelTerm| {
        StoredConditionTerm::written_machine_comparison(
            format,
            relation,
            [operand, MachineOperandView::Shared(&right)],
        )
    };
    let finish = || checked_c_integer_value(&value, source, destination);
    match destination {
        MachineIntegerType::Int32 => {
            if checked {
                let bounds = if source == MachineIntegerType::UInt64 {
                    vec![(
                        written_bound(
                            MachineIntegerType::UInt64,
                            CompareRelation::LessEqual,
                            super::operators::uint64_literal(i32::MAX as u64),
                        ),
                        "int32 narrowing upper bound",
                    )]
                } else {
                    vec![
                        (
                            written_bound(
                                MachineIntegerType::Int64,
                                CompareRelation::GreaterEqual,
                                super::operators::int64_literal(i64::from(i32::MIN)),
                            ),
                            "int32 narrowing lower bound",
                        ),
                        (
                            written_bound(
                                MachineIntegerType::Int64,
                                CompareRelation::LessEqual,
                                super::operators::int64_literal(i64::from(i32::MAX)),
                            ),
                            "int32 narrowing upper bound",
                        ),
                    ]
                };
                for (condition, context) in bounds {
                    add_narrowing_bound_obligation(obligations, assumptions, condition, context)?;
                }
            }
            finish()
        }
        MachineIntegerType::Int64 => {
            if checked {
                add_narrowing_bound_obligation(
                    obligations,
                    assumptions,
                    written_bound(
                        MachineIntegerType::UInt64,
                        CompareRelation::LessEqual,
                        super::operators::uint64_literal(i64::MAX as u64),
                    ),
                    "int64 narrowing upper bound",
                )?;
            }
            finish()
        }
        _ if source == destination => finish(),
        // The node is the same whatever the context knows, so a smart search
        // and the checked trace of its steps produce one term; the identity
        // inside the range is reasoning (`narrowed_cast_identity`), never a
        // context-dependent choice of representation here.
        _ if !checked => finish(),
        _ => {
            if matches!(operand, MachineOperandView::Shared(_)) && source.bits() > 32 {
                return None;
            }
            let (bounds, _) =
                crate::kernel::assumptions::narrowed_cast_identity(operand, source, destination)?;
            for bound in bounds {
                let condition = bound.conditions.into_iter().next()?;
                add_narrowing_bound_obligation(
                    obligations,
                    assumptions,
                    condition,
                    narrowing_context(destination, bound.lower),
                )?;
            }
            // The result is the conversion node, the canonical carrier of the
            // destination. Inside the range the obligations above require,
            // it denotes its operand; the caller files that identity
            // (`checked_narrowing_identity`).
            finish()
        }
    }
}

/// The identity `to_integer(conv(v)) == to_integer(v)` of a checked
/// narrowing whose result `converted` is the conversion node of `source`,
/// and, for an operand of at most 32 bits, the word identity `conv(w) == w`.
///
/// A checked narrowing files its operand's destination-range bounds as the
/// path's obligations (`narrow_integer`), and inside that range the modular
/// conversion leaves the value unchanged. So the identity holds on every
/// path where the obligations do, which is every path that carries them;
/// it is a consequence of the step, as a narrow value's range is. The node
/// is the destination's canonical carrier, the sign or zero extension of
/// its value, and an operand word of at most 32 bits is likewise its own
/// value's extension, so inside the range the two words are equal. That is
/// the form a comparison of words takes, which a Rust narrow result's `==`
/// lowers to. A conversion that cannot change the value, or a folded
/// constant, has no node and files nothing.
pub(in crate::kernel) fn checked_narrowing_identity(
    source: &ProgramValue,
    converted: &ProgramValue,
) -> Vec<Proposition> {
    checked_narrowing_identity_readings(source, converted).unwrap_or_default()
}

fn checked_narrowing_identity_readings(
    source: &ProgramValue,
    converted: &ProgramValue,
) -> Option<Vec<Proposition>> {
    use crate::kernel::MachineOperandView::Shared;

    let (source_type, operand) = source.numeric_value().written_integer_root()?;
    let (carrier, converted) = converted.written_integer_root()?;
    if carrier.bits() >= 32 {
        return None;
    }
    let (MachineCastSpelling::Generic, cast_source, destination, value) =
        Shared(converted).cast()?
    else {
        return None;
    };
    if cast_source != source_type
        || destination != carrier
        || !value.same_predicate_operand(Shared(operand))
    {
        return None;
    }

    let observed = Shared(converted).observe(destination)?;
    let original = Shared(operand).observe(source_type)?;
    let mut identities = vec![Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.condition(observed, original),
        true,
    )];
    if source_type.bits() <= 32 {
        // Each narrow operand is sign or zero extended at its own type.
        let word = |ty: MachineIntegerType, root: &KernelTerm| {
            if ty.bits() < 32 {
                KernelTerm::machine_cast_folded(
                    MachineCastSpelling::Generic,
                    ty,
                    MachineIntegerType::Int32,
                    Shared(root),
                )
            } else {
                root.clone()
            }
        };
        identities.push(Proposition::condition_is(
            StoredConditionTerm::word32_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    Shared(&word(destination, converted)),
                    Shared(&word(source_type, operand)),
                ],
            ),
            true,
        ));
    }
    Some(identities)
}

/// Files one bound of a checked integer narrowing conversion as the
/// obligation the conversion owes.
///
/// A bound the facts refute is filed as well: the conversion then yields its
/// value under an obligation no proof discharges, and the proof reports that
/// bound against the facts that refute it. Narrowing sites construct the
/// comparison without constant folding, so a failed bound still spells its
/// value and endpoint rather than just `false`; constants owe the same
/// obligation.
fn add_narrowing_bound_obligation(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    condition: StoredConditionTerm,
    context: &'static str,
) -> Option<()> {
    if retains_written_statement_domains(assumptions) {
        obligations.push(
            ProofObligation::verification_condition(Proposition::condition_is(condition, true))
                .with_context(context)
                .with_statement_entry_required(true),
        );
        return Some(());
    }
    if add_proof_obligation_with_context(
        obligations,
        assumptions,
        Proposition::condition_is(condition.clone(), true),
        Some(context),
    )
    .is_some()
    {
        return Some(());
    }
    obligations.push(ProofObligation::condition(condition, true).with_context(context));
    Some(())
}

fn narrowing_context(destination: MachineIntegerType, lower: bool) -> &'static str {
    match (destination, lower) {
        (MachineIntegerType::UInt8, true) => "uint8 narrowing lower bound",
        (MachineIntegerType::UInt8, false) => "uint8 narrowing upper bound",
        (MachineIntegerType::Int8, true) => "int8 narrowing lower bound",
        (MachineIntegerType::Int8, false) => "int8 narrowing upper bound",
        (MachineIntegerType::Int16, true) => "int16 narrowing lower bound",
        (MachineIntegerType::Int16, false) => "int16 narrowing upper bound",
        (MachineIntegerType::UInt16, true) => "uint16 narrowing lower bound",
        (MachineIntegerType::UInt16, false) => "uint16 narrowing upper bound",
        _ => "integer narrowing bound",
    }
}

pub(in crate::kernel) fn cast_program_value_to_type(
    value: ProgramValue,
    target_type: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Result<ProgramValue, RuntimeError> {
    cast_program_value_to_type_with_integer_origin(
        value,
        target_type,
        conversion,
        obligations,
        assumptions,
        None,
    )
}

/// A pointer conversion, written or implicit. C11 6.3.2.3p7 gives one
/// conversion a meaning of its own: converting to a character pointer forms
/// a view of the object's bytes. That view spans the allocation (TS 6010's
/// provenance granularity), so it is not bounded by the member the operand
/// was formed from. A conversion between character types keeps the existing
/// view, and every other conversion, including to `void *`, keeps the value
/// (`design/pointer-model.md`).
///
/// Click's untyped `Pointer(Opaque)` is not a C type, so a cast to or
/// from it is no C conversion: it keeps the value and forms no byte view.
pub(in crate::kernel) fn cast_pointer_value(pointer: Pointer, target_type: ProgramType) -> Pointer {
    let forms_byte_view = is_character_pointer(target_type)
        && !is_character_pointer(pointer.program_type())
        && pointer.program_type() != ProgramType::Opaque.ptr();
    let pointer = pointer.with_type(target_type);
    if forms_byte_view {
        pointer.with_root_bounds()
    } else {
        pointer
    }
}

/// A pointer to a structure's initial member, converted to the structure's
/// type, points to the structure (C11 6.7.2.1p15). When the operand's array
/// object is a member starting at its address and narrower than the struct,
/// the result's array object is the `size` bytes of the struct there. An
/// operand whose bounds are not yet known keeps them: they remain the opaque
/// domain the bounds evidence of each access decides. Whether such a struct exists
/// is the effective-type question each access through the result already
/// asks (C11 6.5p7). Any other operand keeps its value: a pointer inside a
/// member is not an initial member's, and an array object that already
/// covers the struct, such as an allocation used as an array of it, is not
/// narrowed.
fn struct_view_of_initial_member(pointer: Pointer, size: u32) -> Pointer {
    if pointer.is_null() || pointer.address().base.is_function() {
        return pointer;
    }
    match pointer.bounds() {
        Some(bounds)
            if bounds.start() == pointer.address()
                && bounds.constant_width().is_some_and(|width| width < size) =>
        {
            let start = pointer.address().clone();
            pointer.with_bounds(Some(SubobjectBounds::constant(start, size)))
        }
        _ => pointer,
    }
}

fn is_character_pointer(program_type: ProgramType) -> bool {
    matches!(
        program_type,
        ProgramType::Pointer(interned!(ProgramType::UInt8))
            | ProgramType::Pointer(interned!(ProgramType::Int8))
    )
}

fn lp64_cast_is_null(
    word: MachineOperandView<'_>,
    assumptions: &PureFactContext,
    fact_choice: &'static str,
) -> bool {
    if word.written_unsigned64_constant() == Some(0) {
        return true;
    }
    let zero = StoredConditionTerm::pointer_word_is_zero(word);
    if assumptions.decide_boolean_operand(zero.producer_view()) == Some(true) {
        crate::kernel::fact_stability::chosen_by_facts(fact_choice);
        true
    } else {
        false
    }
}

/// Cast a plain LP64 word without treating its numeric facts as provenance.
/// Logical casts can use their exact borrowed operand without building a
/// public machine value or inventing a fresh pointer identity.
pub(in crate::kernel) fn cast_plain_lp64_operand_to_pointer(
    term: MachineOperandView<'_>,
    target_type: ProgramType,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    integer_pointer_origin: Option<Address>,
) -> Result<ProgramValue, RuntimeError> {
    if lp64_cast_is_null(
        term,
        assumptions,
        "null pointer from a fact that the word is zero",
    ) {
        return Ok(ProgramValue::typed_pointer(Address::null(), target_type));
    }
    // Numeric tag equations recover coordinates and source object class,
    // never the original provenance or bounds.
    match super::pointer_tags::cast_tagged_address_to_pointer_view(
        term, assumptions, obligations, target_type,
    ) {
        Ok(Some(pointer)) if pointer.address() == &Address::null() => Ok(ProgramValue::Pointer(pointer)),
        Ok(Some(pointer)) => {
            let origin = integer_pointer_origin.ok_or_else(|| RuntimeError::PointerConversion(
                "integer-to-pointer cast requires a complete representation or a fresh cast identity".into(),
            ))?;
            Ok(ProgramValue::Pointer(Pointer::new(origin, target_type)
                .with_address(pointer.address().clone())
                .with_declared_object_class(pointer.object_class())))
        }
        Ok(None) => Err(RuntimeError::PointerConversion(
            "integer-to-pointer cast requires an unchanged pointer representation, a recorded address, or zero".to_string(),
        )),
        Err(message) => Err(RuntimeError::PointerConversion(message)),
    }
}

fn cast_program_value_to_type_with_integer_origin(
    value: ProgramValue,
    target_type: ProgramType,
    conversion: IntegerConversion,
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    integer_pointer_origin: Option<Address>,
) -> Result<ProgramValue, RuntimeError> {
    // A cast keeps a wide pointer's count: a slice pointer retypes only to
    // another slice pointer type, as Rust's `as` between `*const [T]` and
    // `*const [U]` does. A cast never builds a slice from a thin pointer or
    // an integer, and never drops a slice's count
    // (`design/rust-slice-values.md`, "Representation").
    let wide_source = matches!(&value, ProgramValue::Pointer(pointer) if pointer.is_wide());
    if wide_source || target_type.is_slice_pointer() {
        return match value {
            ProgramValue::Pointer(pointer) if wide_source && target_type.is_slice_pointer() => {
                Ok(ProgramValue::Pointer(pointer.with_type(target_type)))
            }
            _ => Err(RuntimeError::ThinPointerRequired {
                operation: if wide_source {
                    "a cast of a slice"
                } else {
                    "a cast to a slice pointer type"
                },
            }),
        };
    }
    if target_type.is_thin_pointer() {
        match value {
            ProgramValue::PointerInteger(record)
                if !matches!(
                    target_type,
                    ProgramType::Pointer(interned!(ProgramType::Function(_)))
                ) =>
            {
                // Numeric observations cannot choose the representation carrier.
                // A checked tagged value must have its tag removed before use.
                let pointer = match record.kind {
                    PointerIntegerKind::Exact => *record.pointer,
                    PointerIntegerKind::Word {
                        changed_bits,
                        unchecked,
                    } => {
                        if changed_bits != 0 {
                            return Err(RuntimeError::PointerConversion(
                                "integer-to-pointer cast requires modified tag bits cleared".into(),
                            ));
                        }
                        // Facts only discharge or refute the recorded checks;
                        // the pointer below never depends on them.
                        for check in &unchecked {
                            super::pointer_tags::discharge_word_tag_check(
                                check,
                                assumptions,
                                obligations,
                            )
                            .map_err(RuntimeError::PointerConversion)?;
                        }
                        // A logical cast must name the same value before its
                        // own relationship is assumed. Numeric address choices
                        // belong to execution, never to this carrier's name.
                        record.pointer.with_address(
                            Address::from_numeric_program_word(&record.numeric)
                                .ok_or(RuntimeError::TypeMismatch)?,
                        )
                    }
                    PointerIntegerKind::Tagged => {
                        let (_, bits) = record
                            .numeric
                            .written_integer_operand()
                            .ok_or(RuntimeError::TypeMismatch)?;
                        let recovered = super::pointer_tags::cast_tagged_address_to_pointer_view(
                            bits,
                            assumptions,
                            obligations,
                            target_type,
                        )
                        .map_err(RuntimeError::PointerConversion)?;
                        if recovered.as_ref().map(Pointer::address)
                            != Some(record.pointer.address())
                        {
                            return Err(RuntimeError::PointerConversion(
                                "integer-to-pointer cast requires the original pointer with its tag cleared".into(),
                            ));
                        }
                        *record.pointer
                    }
                };
                return Ok(ProgramValue::Pointer(pointer.with_type(target_type)));
            }
            ProgramValue::Pointer(pointer) => {
                return Ok(ProgramValue::Pointer(cast_pointer_value(
                    pointer,
                    target_type,
                )));
            }
            // An address without a complete representation record reconstructs
            // an opaque provenance. Numeric facts cannot supply pointer bounds.
            value @ (ProgramValue::UInt64(_) | ProgramValue::Int64(_))
                if !matches!(
                    target_type,
                    ProgramType::Pointer(interned!(ProgramType::Function(_)))
                ) =>
            {
                let (_, term) = value.written_integer_operand().expect("plain LP64 operand");
                return cast_plain_lp64_operand_to_pointer(
                    term,
                    target_type,
                    obligations,
                    assumptions,
                    integer_pointer_origin,
                );
            }
            value => {
                return coerce_program_value_to_type_as(
                    value,
                    target_type,
                    conversion,
                    obligations,
                    assumptions,
                )
                .ok_or(RuntimeError::TypeMismatch);
            }
        }
    }
    if let ProgramValue::Pointer(pointer) = &value {
        // Pointer-to-integer conversion under LP64: the integer is the
        // pointer's address term, which keeps the exact source pointer. Null
        // is the integer zero; function addresses are not modeled.
        if !matches!(target_type, ProgramType::UInt64 | ProgramType::Int64) {
            return Err(RuntimeError::PointerConversion(
                "pointer-to-integer cast requires a 64-bit integer type under the LP64 \
                 profile; a narrower integer cannot hold a pointer"
                    .to_string(),
            ));
        }
        if pointer.base.is_function()
            || matches!(
                pointer.program_type(),
                ProgramType::Pointer(interned!(ProgramType::Function(_)))
            )
        {
            return Err(RuntimeError::PointerConversion(
                "function addresses do not convert to integers".to_string(),
            ));
        }
        let numeric = if target_type == ProgramType::UInt64 {
            ProgramValue::UInt64(RetainedUInt64::from_pointer_address(pointer))
        } else {
            let root = KernelTerm::rewritten_integer_address(
                MachineIntegerType::Int64,
                pointer.address(),
                pointer.object_class(),
            );
            ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_operator_result(root)
                    .map_err(|_| RuntimeError::TypeMismatch)?,
            )
        };
        return Ok(ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(numeric),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        }));
    }
    coerce_program_value_to_type_as(value, target_type, conversion, obligations, assumptions)
        .ok_or(RuntimeError::TypeMismatch)
}

/// The undefined behavior of operating on `value` when it is a pointer into
/// an allocation the current state has freed, or to a local whose lifetime
/// has ended.
///
/// C11 6.2.4p2 makes a pointer's value indeterminate when its pointee's
/// lifetime ends, and Annex J.2 lists using such a value as undefined. Reading
/// the pointer out of a cell, storing it, or passing or returning it as a
/// pointer is not such a use in Click's model; comparing it (with anything,
/// null included), subtracting or offsetting it, testing its truth, or
/// converting it to an integer or `_Bool` (by a cast, or implicitly at an
/// assignment, a `return`, or a call argument) is. The evidence is positive: the pointer's own block holds an
/// exact deallocated base or an offset into one (see
/// [`SymbolicMemory::deallocated_heap_allocation_holding`]). A pointer whose block
/// is neither shown freed nor shown live keeps its ordinary meaning.
pub(in crate::kernel) fn freed_pointer_use(
    state: &ExecutionState,
    value: &ProgramValue,
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    let ProgramValue::Pointer(pointer) = value else {
        return None;
    };
    freed_shared_pointer_use(state, pointer.shared(), assumptions)
}

/// [`freed_pointer_use`] for a retained pointer handle, read in place.
pub(in crate::kernel) fn freed_shared_pointer_use(
    state: &ExecutionState,
    pointer: &crate::kernel::SharedPointer,
    assumptions: &PureFactContext,
) -> Option<UndefinedBehavior> {
    let address = &pointer.node().address;
    if address.is_null() || address.atom().is_function() {
        return None;
    }
    if state.memory().is_ended_local_block(address.atom()) {
        return Some(UndefinedBehavior::EndedLocalPointerUse);
    }
    if state.memory().has_ended_local()
        && address
            .export()
            .is_ok_and(|address| known_ended_local_at(state, &address, assumptions))
    {
        return Some(UndefinedBehavior::EndedLocalPointerUse);
    }
    if !state.maybe_freed.is_empty()
        && state.maybe_freed.contains_key(address.atom())
        && !address
            .export()
            .is_ok_and(|address| known_null_or_live(state, &address, assumptions))
    {
        return Some(UndefinedBehavior::FreedPointerUse);
    }
    if state.joined_from.contains_key(address.atom())
        && address
            .export()
            .is_ok_and(|address| joined_value_may_be_freed(state, &address, assumptions))
    {
        return Some(UndefinedBehavior::FreedPointerUse);
    }
    if state.memory().heap_has_no_stale_pointers() {
        return None;
    }
    // The freed bases are written addresses; an observation key's inline
    // call block takes its written identity here, as the pointer's export did.
    let address = address.export().expect("retained pointer address");
    if state.memory().first_reallocating_block().is_some()
        && ended_through_copies(
            state,
            &address,
            assumptions,
            &|pointer| known_reallocating_block_at(state, pointer, assumptions),
            &|| state.memory().first_reallocating_block(),
        )
        .is_some()
    {
        return Some(UndefinedBehavior::ReallocatedPointerUse);
    }
    freed_allocation_reached(state, &address, assumptions)
        .or_else(|| freed_allocation_holding_open_place(state, &address, assumptions))
        .or_else(|| {
            crate::instrumentation::measure_operation(
                "kernel",
                "freed pointer",
                "folded owner facts",
                || freed_allocation_told_by_folded_owner(state, &address, assumptions),
            )
        })
        .map(|(_, across_a_loop)| match across_a_loop {
            true => UndefinedBehavior::PossiblyFreedPointerUse,
            false => UndefinedBehavior::FreedPointerUse,
        })
}

/// Whether `address` is known to equal a pointer into one local whose lifetime
/// has ended, as a call's result that its contract equates with the argument.
/// An object after or before that local can have the address of its end or
/// start, so a pointer shown to be into a live object, or null, does not count.
fn known_ended_local_at(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let graph = &assumptions.equality_graph;
    let mut place = graph.storage_address(address);
    let mut start = place.offset.as_const() == Some(0);
    if place.base == address.base
        && let Some(open) = graph.open_place(address)
    {
        place = graph.storage_address(&open);
        start = true;
    }
    if place.base == address.base || !state.memory().is_ended_local_block(&place.base) {
        return false;
    }
    let edge = FreedPlace { start, end: true };
    !super::points_into_live_object(state, address, edge, assumptions)
        && !known_null(address.clone(), assumptions)
}

/// The freed allocation that a fact puts `address` in without naming the place,
/// as `exists k { result == p + k }` does. A live object can have the address
/// of its start or end, so one shown to hold `address` excludes it.
fn freed_allocation_holding_open_place(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<(Address, bool)> {
    let object = assumptions.equality_graph.open_place(address)?;
    let anywhere = FreedPlace {
        start: true,
        end: true,
    };
    known_freed_allocation_at(state, &object, assumptions).filter(|_| {
        !super::points_into_live_object(state, address, anywhere, assumptions)
            && !known_null(address.clone(), assumptions)
    })
}

/// [`freed_allocation_reached`] for a pointer read from a cell of a folded resource,
/// under what that resource states about its own cells. Its facts are read for
/// this question only and stay out of the proof.
///
/// Two keyed lookups find the resource: the view that holds the cell, and the
/// owner it was projected from. Only that owner's clauses are read.
fn freed_allocation_told_by_folded_owner(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<(Address, bool)> {
    let read = address.as_loaded_value()?;
    let extent = crate::kernel::AccessExtent::Bytes(crate::kernel::C_POINTER_BYTE_WIDTH);
    let resources = state.resources();
    let view =
        resources.member_keeping_access(&read.defining_address, extent, None, None, assumptions)?;
    let Resource::Instance(instance) = resources.owner_projecting_view(view)?.resource() else {
        return None;
    };
    let stated = crate::kernel::functions::folded_instance_facts(instance, state, assumptions);
    if stated.is_empty() {
        return None;
    }
    let told = stated
        .into_iter()
        .fold(assumptions.clone(), PureFactContext::assume_proposition);
    freed_allocation_reached(state, address, &told)
}

/// Whether one of the pointers that `address`, the unknown value of a join,
/// stands for is freed by now. A pointer does not count if this path knows that it
/// differs from the value, or that it came from an arm not taken. Nor does any if
/// the value is known to be one that is not freed. One lookup, and the pointers
/// the joins recorded.
fn joined_value_may_be_freed(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if state.has_no_stale_pointers() || known_null_or_live(state, address, assumptions) {
        return false;
    }
    let joined = Address::new(address.base.clone(), AddressOffset::constant(0));
    let decided = |condition: &StoredConditionTerm| {
        decide_stored_with_facts(assumptions, &ExecutionFacts::new(), condition)
    };
    let refuted = |condition: &StoredConditionTerm, had: bool| decided(condition) == Some(!had);
    let Some(values) = state.values_joined_in(&address.base, &refuted) else {
        return true;
    };
    let equal = |value: &Address| {
        decided(&super::operators::pointer_equality_condition(
            joined.clone(),
            value.clone(),
        ))
    };
    // A C comparison says only that the addresses differ, and then the pointers do.
    let differs = |value: &Address| {
        let apart =
            super::operators::program_pointer_comparison_condition(joined.clone(), value.clone());
        equal(value) == Some(false) || decided(&apart) == Some(false)
    };
    let is_freed = |state: &ExecutionState, value: &Address| {
        state.maybe_freed.contains_key(&value.base)
            || freed_allocation_at(state, value, assumptions).is_some()
    };
    let (freed, usable): (Vec<_>, Vec<_>) = values.iter().partition(|value| {
        // Another path may have freed it, not the one that held it. The end of a
        // local is never only another path's.
        state.memory().is_ended_local_block(&value.pointer.base)
            || is_freed(state, &value.pointer)
                && state
                    .as_on_path_of(value)
                    .is_none_or(|on_path| is_freed(&on_path, &value.pointer))
    });
    freed.into_iter().any(|value| !differs(&value.pointer))
        && !usable
            .into_iter()
            .any(|value| equal(&value.pointer) == Some(true))
}

/// The most pointers a read is followed to through the writes that may have
/// left them in its cell.
const COPIES_FOLLOWED: usize = 8;

/// The freed allocation that `address` is known to point into, or that a copy
/// left in the cell it was read from does.
pub(in crate::kernel) fn freed_allocation_at(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<Address> {
    freed_allocation_reached(state, address, assumptions).map(|(freed, _)| freed)
}

/// [`freed_allocation_at`], and whether a loop's head is between the read and
/// the free, so that the pointer is into the block only if the passes left
/// alone the cell it was read from.
fn freed_allocation_reached(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<(Address, bool)> {
    ended_through_copies(
        state,
        address,
        assumptions,
        &|pointer| known_freed_allocation_at(state, pointer, assumptions),
        &|| {
            let any = state.memory().first_freed_allocation()?;
            Some((any, false))
        },
    )
}

/// The block passed to an undecided `realloc` that `address` is known to point
/// into, if any.
fn known_reallocating_block_at(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<Address> {
    if state.memory().is_in_reallocating_block(address) {
        return Some(address.clone());
    }
    ended_allocation_at(state, address, assumptions, |memory, place, is_live, _| {
        memory.reallocating_block_equal_to(place, assumptions, is_live)
    })
    .map(|(block, _)| block)
}

/// The block `known` gives for `address`, or for a pointer that one of the last
/// writes to the cell it was read from may have left there, as a `memcpy` of a
/// pointer does, or for one that a fact states to be the same pointer, as a
/// contract's `a[1] == old(a[1])` does. Follows at most [`COPIES_FOLLOWED`] pointers, each through a
/// fixed number of steps; when there are more, `any` block is the answer unless
/// the pointer is shown live or null.
fn ended_through_copies<Ended>(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
    known: &dyn Fn(&Address) -> Option<Ended>,
    any: &dyn Fn() -> Option<Ended>,
) -> Option<Ended> {
    let ended = known(address);
    if ended.is_some() || !matches!(address.base, AddressBase::Load(_)) {
        return ended;
    }
    // Asked only once a copy leads to an ended block.
    let shown = std::cell::OnceCell::new();
    let shown = || {
        *shown.get_or_init(|| super::operators::is_shown_live_or_null(state, address, assumptions))
    };
    let mut pending = vec![address.clone()];
    let mut seen = pending.clone();
    while let Some(read) = pending.pop() {
        let mut copies = super::operators::addresses_written_where_read(&read, assumptions);
        let Some(stated) = assumptions.few_stated_same_reads(&read, COPIES_FOLLOWED) else {
            return any().filter(|_| !shown());
        };
        copies.extend(stated.cloned());
        for copied in copies {
            if seen.contains(&copied) {
                continue;
            }
            if seen.len() > COPIES_FOLLOWED {
                // One of the others may be to an ended block.
                return any().filter(|_| !shown());
            }
            seen.push(copied.clone());
            if let Some(ended) = known(&copied)
                && !shown()
                && !known_different(address, &copied, assumptions)
            {
                return Some(ended);
            }
            pending.push(copied);
        }
    }
    None
}

/// Whether the facts of this path say that the two pointers differ.
fn known_different(left: &Address, right: &Address, assumptions: &PureFactContext) -> bool {
    let equal = StoredConditionTerm::address_equal(left, right);
    decide_stored_with_facts(assumptions, &ExecutionFacts::new(), &equal) == Some(false)
}

/// The freed allocation that `address` is known to point into, if any, and
/// whether a loop's head is between the read and the free.
pub(in crate::kernel) fn known_freed_allocation_at(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
) -> Option<(Address, bool)> {
    ended_allocation_at(
        state,
        address,
        assumptions,
        |memory, place, is_live, replaced| {
            memory
                .deallocated_heap_allocation_holding(place, assumptions)
                .filter(|_| !replaced())
                .or_else(|| {
                    memory.deallocated_heap_allocation_equal_to(place, assumptions, is_live)
                })
        },
    )
}

/// The allocation `find` gives for `address`, or for the pointer it was read
/// as before the last few steps, and whether one of those was a loop's head.
/// `find` takes a test for a live place, and one for a cell that is shown to
/// hold another pointer than before the loop.
fn ended_allocation_at(
    state: &ExecutionState,
    address: &Address,
    assumptions: &PureFactContext,
    find: impl Fn(
        &SymbolicMemory,
        &Address,
        &dyn Fn(FreedPlace) -> bool,
        &dyn Fn() -> bool,
    ) -> Option<Address>,
) -> Option<(Address, bool)> {
    // A live object, or its end, can have the address of the freed block's
    // end, or a new block that of its start. A null pointer is on a path where
    // the two are not equal.
    let known_apart = |place: &Address, freed| {
        super::points_into_live_object(state, place, freed, assumptions)
            || known_null(place.clone(), assumptions)
    };
    // What shows the object live may speak of the cell as it was before a store
    // or a call that kept it. Asked only for the edge of a freed block, and once.
    let earlier_names = std::cell::OnceCell::new();
    let known_apart_before = |freed: FreedPlace| {
        (freed.start || freed.end)
            && earlier_names
                .get_or_init(|| {
                    super::names_before_kept_calls_on_every_path(
                        address,
                        state.resources(),
                        assumptions,
                    )
                })
                .iter()
                .any(|name| known_apart(name, freed))
    };
    // A pointer read from a cell the last few steps kept is the one the cell
    // held before them.
    let mut place = Some(address.clone());
    let mut member = None;
    // Past a loop's head, only what was freed before the loop counts: a pass may
    // have changed the cell before it freed another block.
    let mut at_entry: Option<crate::kernel::primitives::SharedMemory> = None;
    for _ in 0..=KEPT_STEPS {
        let earlier = place?;
        let memory = at_entry
            .as_ref()
            .map_or(state.memory(), |entry| entry.memory());
        let ended = find(
            memory,
            &earlier,
            &|freed| {
                known_apart(address, freed)
                    || known_apart(&earlier, freed)
                    || known_apart_before(freed)
            },
            &|| at_entry.is_some() && known_apart(address, FreedPlace::default()),
        );
        if let Some(ended) = ended {
            return Some((ended, at_entry.is_some()));
        }
        let (before, entered) = state.read_before_kept(&earlier, &mut member, assumptions)?;
        if let Some(entered) = entered {
            at_entry = Some(entered.seen_memory());
        }
        place = Some(before);
    }
    None
}

/// The most pointers stated to be one pointer that are asked whether they are live.
const SAME_POINTERS_ASKED: usize = 8;

/// Whether the facts of this path say that `place` is null, or in an object that
/// is still live, or one of the two, as `z == 0 or z == p` does. A pointer stated
/// to be the same one may show it, as `q + i` does of `z == q + i`. Keyed lookups.
fn known_null_or_live(
    state: &ExecutionState,
    place: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let shown = |known: &PureFactContext| {
        super::operators::is_shown_live_or_null(state, place, known)
            || known
                .stated_same_pointers(place)
                .take(SAME_POINTERS_ASKED)
                .any(|same| super::operators::is_shown_live_or_null(state, same, known))
    };
    if shown(assumptions) {
        return true;
    }
    if !assumptions.has_disjunction_facts() {
        return false;
    }
    let null = super::operators::pointer_is_null_condition(place.clone());
    let otherwise = Proposition::condition_is(null, false);
    let otherwise = assumptions.clone().assume_proposition(otherwise);
    otherwise.is_inconsistent() || shown(&otherwise)
}

/// Whether the facts of this path say that `place` is null.
fn known_null(place: Address, assumptions: &PureFactContext) -> bool {
    let null = super::operators::pointer_is_null_condition(place);
    decide_stored_with_facts(assumptions, &ExecutionFacts::new(), &null) == Some(true)
}

/// How many frees, calls and stores a pointer read is followed back across.
const KEPT_STEPS: usize = 4;

/// Whether the program converts to an integer a pointer to a block a call
/// returned, and nothing shows that the block is still live. Its value may then
/// be indeterminate (C11 6.2.4p2). Facts only allow the conversion; they do not
/// choose its term.
fn converts_possibly_ended_block(
    state: &ExecutionState,
    value: &ProgramValue,
    assumptions: &PureFactContext,
) -> bool {
    let ProgramValue::Pointer(pointer) = value else {
        return false;
    };
    !SpecificationAccessScope::is_active()
        && state.memory().is_new_heap_object(pointer.address())
        && !super::operators::is_shown_live_or_null(state, pointer.address(), assumptions)
}

/// Refuses each value path whose value is a pointer into a freed allocation;
/// see [`freed_pointer_use`]. Every other path is kept as it is.
pub(in crate::kernel) fn refuse_freed_pointer_value_paths(
    state: &ExecutionState,
    paths: Vec<ExpressionPath>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    if state.has_no_stale_pointers() {
        return paths;
    }
    paths
        .into_iter()
        .map(|path| match &path.outcome {
            ExpressionOutcome::Value(value) => match freed_pointer_use(state, value, assumptions) {
                Some(undefined_behavior) => ExpressionPath {
                    outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                    ..path
                },
                None => path,
            },
            _ => path,
        })
        .collect()
}

/// Evaluates a controlling expression whose value will be tested for truth
/// (`if`, loops, `?:`, `!`, `&&`, `||`, `assert`). Testing a freed pointer's
/// truth compares it with null, so such a value is refused here; see
/// [`freed_pointer_use`].
pub(in crate::kernel) fn evaluate_program_condition_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        evaluate_retained_condition_paths(state, condition, assumptions, budget)?
            .into_iter()
            .map(ExecutionValuePath::into_native)
            .collect(),
    )
}

pub(in crate::kernel) fn evaluate_retained_condition_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    let mut paths = evaluate_expression_value_paths(state, condition, assumptions, budget)?;
    for path in &mut paths {
        let ExpressionOutcome::Value(value) = &path.outcome else {
            continue;
        };
        let Some(pointer) = value.pointer() else {
            continue;
        };
        if !state.has_no_stale_pointers()
            && let Some(error) =
                retained_expression::freed_expression_value_pointer_use(state, value, assumptions)
        {
            path.outcome = ExpressionOutcome::UndefinedBehavior(error);
        } else if pointer.is_wide() {
            path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                operation: "a truth test",
            });
        }
    }
    Ok(paths)
}

pub(in crate::kernel) fn coerce_program_null_pointer_constant(
    value: ProgramValue,
    target_type: ProgramType,
) -> Option<ProgramValue> {
    if target_type.accepts(&value) {
        return Some(match value {
            ProgramValue::Pointer(pointer) => ProgramValue::Pointer(pointer.with_type(target_type)),
            value => value,
        });
    }
    match (target_type, value) {
        (target_type, ProgramValue::Int32(literal_word))
            if let Some(0) =
                MachineOperandView::Shared(literal_word.operand_root()).written_word32_bits()
                && target_type.is_thin_pointer() =>
        {
            Some(ProgramValue::typed_pointer(Address::null(), target_type))
        }
        _ => None,
    }
}

/// Explicit compatibility boundary for consumers that still require native values.
pub(in crate::kernel) fn evaluate_program_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        evaluate_expression_value_paths(state, expression, assumptions, budget)?
            .into_iter()
            .map(|path| path.map_value(crate::kernel::execution_value::ExecutionValue::into_native))
            .collect(),
    )
}

/// A wide scalar carries either a variable or a value produced at its own
/// 128-bit format. This also applies to literals substituted into a program.
pub(super) fn valid_expression_carrier(value: &ProgramValue) -> bool {
    !matches!(value, ProgramValue::Int128(_) | ProgramValue::UInt128(_))
        || value.program_type().accepts(value)
}

pub(super) fn evaluate_native_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    budget.consume_expression_step()?;
    type BinaryOp = fn(
        ProgramValue,
        ProgramValue,
        ExecutionFacts,
        Vec<ProofObligation>,
        &PureFactContext,
    ) -> Vec<ExpressionPath>;
    let binary = |left: &ProgramExpression,
                  right: &ProgramExpression,
                  apply: BinaryOp,
                  budget: &mut ExecutionBudget| {
        evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| apply(left, right, facts, obligations, assumptions),
        )
    };
    let bitwise = |left: &ProgramExpression,
                   right: &ProgramExpression,
                   operation,
                   budget: &mut ExecutionBudget| {
        evaluate_program_value_binary_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            |left, right, facts, obligations| {
                apply_program_bitwise_binary(
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                    operation,
                )
            },
        )
    };
    let mut paths = match expression {
        ProgramExpression::Value(value) if value.program_type() == ProgramType::Void => {
            vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Value(value) => {
            // A value the kernel substituted into an expression is introduced
            // to it here, as a read introduces a stored one.
            let mut facts = ExecutionFacts::new();
            super::expression::add_retained_local_range_facts(
                &mut facts,
                assumptions,
                value.value(),
            );
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value.old_form().clone()),
                facts,
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Variable(name)
            if state.locals.binding(name).is_none()
                && name
                    .static_id()
                    .and_then(|id| id.metadata())
                    .is_some_and(|metadata| metadata.program_type.is_aggregate()) =>
        {
            let metadata = name
                .static_id()
                .and_then(|id| id.metadata())
                .expect("prepared static object");
            let pointer_type = metadata
                .program_type
                .array_element_type()
                .unwrap_or(metadata.program_type)
                .ptr();
            vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::typed_pointer(
                    SymbolicMemory::global_pointer(name),
                    pointer_type,
                )),
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Variable(name)
            if state.locals.is_array_object(name) || state.locals.is_aggregate_object(name) =>
        {
            let pointer = state
                .locals
                .slot(name)
                .expect("array binding must carry a stack slot")
                .clone();
            vec![ExpressionPath {
                outcome: if state.memory().has_block(&pointer.base) {
                    ExpressionOutcome::Value(ProgramValue::typed_pointer(
                        pointer,
                        match state.locals.binding(name) {
                            Some(LocalBinding::AggregateObject { layout, .. }) => {
                                layout.address_type()
                            }
                            Some(LocalBinding::ArrayObject { program_type, .. }) => program_type
                                .array_element_type()
                                .expect("array binding")
                                .ptr(),
                            _ => unreachable!("array or aggregate binding"),
                        },
                    ))
                } else {
                    ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(name.to_string()))
                },
                facts: Vec::new().into(),
                obligations: Vec::new(),
            }]
        }
        ProgramExpression::Variable(_) => {
            read_program_lvalue_expression_paths(state, expression, assumptions, budget)?
        }
        // The term this statement's own call step returned.
        ProgramExpression::StringLiteral(identity) => vec![ExpressionPath {
            outcome: state
                .literal_values
                .get(identity)
                .map(|value| ExpressionOutcome::Value(value.native().into_owned()))
                .unwrap_or_else(|| {
                    ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        identity.to_string(),
                    ))
                }),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::StepResult { step, .. } => vec![ExpressionPath {
            outcome: match state
                .step_results
                .as_ref()
                .and_then(|results| results.get(step))
            {
                Some(value) => ExpressionOutcome::Value(value.native().into_owned()),
                None => ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(format!(
                    "the result of step {step}, read before the step ran"
                ))),
            },
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::FunctionAddress(name) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(ProgramValue::typed_pointer(
                Address::function(name.clone()),
                ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr(),
            )),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::Cast {
            expression,
            target_type,
            integer_mode,
            pointee_struct_size,
            // The pointee's volatility belongs to an access through the
            // result, which carries it from its own lvalue type.
            pointee_volatile: _,
            pointee_constant: _,
            explicit_qualification,
        } => evaluate_program_cast_paths(
            state,
            expression,
            *target_type,
            *integer_mode,
            *pointee_struct_size,
            *explicit_qualification,
            assumptions,
            budget,
        )?,
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => evaluate_program_conditional_paths(
            state,
            condition,
            then_branch,
            else_branch,
            assumptions,
            budget,
        )?,
        ProgramExpression::Negate(expression) => {
            evaluate_program_negate_paths(state, expression, assumptions, budget)?
        }
        ProgramExpression::FloatNegate(expression) => {
            super::retained_expression::float_negate_paths(state, expression, assumptions, budget)?
                .into_iter()
                .map(ExpressionPath::into_native)
                .collect()
        }
        ProgramExpression::EnumProject { projection, value } => {
            evaluate_program_enum_project_paths(state, projection, value, assumptions, budget)?
                .into_iter()
                .map(ExpressionPath::into_native)
                .collect()
        }
        ProgramExpression::Pack { observation, value } => {
            evaluate_program_pack_paths(state, observation, value, assumptions, budget)?
                .into_iter()
                .map(ExpressionPath::into_native)
                .collect()
        }
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => evaluate_program_enum_construct_paths(
            state,
            *enum_type,
            variant,
            fields,
            assumptions,
            budget,
        )?
        .into_iter()
        .map(ExpressionPath::into_native)
        .collect(),
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => evaluate_program_enum_field_paths(state, value, variant, *index, assumptions, budget)?
            .into_iter()
            .map(ExpressionPath::into_native)
            .collect(),
        ProgramExpression::EnumIs { value, variant } => {
            evaluate_program_enum_is_paths(state, value, variant, assumptions, budget)?
        }
        ProgramExpression::SliceLength(slice) => evaluate_program_slice_component_paths(
            state,
            slice,
            "`.len()`",
            |slice| slice.retained_element_count().map(ProgramValue::UInt64),
            assumptions,
            budget,
        )?,
        ProgramExpression::SliceData(slice) => evaluate_program_slice_component_paths(
            state,
            slice,
            "`.as_ptr()`",
            |slice| Some(ProgramValue::Pointer(slice.as_ptr())),
            assumptions,
            budget,
        )?,
        ProgramExpression::SliceFromRawParts { data, count } => {
            evaluate_program_value_binary_paths(
                state,
                data,
                count,
                assumptions,
                budget,
                |data, count, facts, obligations| {
                    vec![ExpressionPath {
                        outcome: crate::kernel::spec::slice_from_raw_parts_outcome(data, count),
                        facts,
                        obligations,
                    }]
                },
            )?
        }
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => evaluate_program_float_classification_paths(
            state,
            expression,
            *classification,
            assumptions,
            budget,
        )?,
        ProgramExpression::AddressOf(target)
            if retains_written_statement_domains(assumptions)
                && let ProgramExpression::Index(base, index) = target.as_ref() =>
        {
            retained_expression::evaluate_index_address_paths(
                state,
                target,
                [base, index],
                retained_expression::PointerResultUse::Value,
                assumptions,
                budget,
            )?
        }
        ProgramExpression::AddressOf(target) => {
            address_of_lvalue_paths(state, target, assumptions, budget)?
        }
        ProgramExpression::CheckedObjectAddress(extent, target) => {
            let width =
                program_expression_lvalue_type(state, target).and_then(|ty| extent.byte_width(ty));
            let mut paths = address_of_lvalue_paths(state, target, assumptions, budget)?;
            for path in &mut paths {
                if let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = &path.outcome {
                    let Some(width) = width else {
                        path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
                        continue;
                    };
                    let outside_known_block = match (
                        pointer.address().offset.as_const(),
                        state
                            .memory()
                            .block_allocation_size(&pointer.address().base)
                            .and_then(|size| size.constant_bytes()),
                    ) {
                        (Some(offset), Some(size)) => {
                            offset < 0
                                || offset
                                    .checked_add(i64::from(width))
                                    .is_none_or(|end| end > i64::from(size))
                        }
                        _ => false,
                    };
                    if pointer.address().is_in_null_block()
                        || outside_known_block
                        || state.memory().is_ended_local_address(pointer.address())
                        || state
                            .memory()
                            .is_deallocated_heap_address(pointer.address(), assumptions)
                    {
                        path.outcome =
                            ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory);
                        continue;
                    }
                    let loadable = || {
                        Proposition::memory_loadable(
                            state.memory(),
                            state.memory_point(),
                            pointer.address().clone(),
                            crate::kernel::StoredMachineTerm::from(width),
                            false,
                        )
                    };
                    let context =
                        "reference binding requires live storage for the complete referent";
                    if retains_written_statement_domains(assumptions) {
                        if !state.memory().access_in_bounds(pointer.address(), width) {
                            path.obligations.push(
                                ProofObligation::verification_condition(loadable())
                                    .with_context(context)
                                    .with_statement_entry_required(true),
                            );
                        }
                        continue;
                    }
                    // A wide range states no loadable fact, which counts
                    // bytes in 32 bits. A held range that permits reading
                    // the whole referent is the same evidence of live
                    // storage, and is what a load of it would rest on.
                    if !assumptions.proves_memory_loadable(
                        state.memory(),
                        &state.memory_point(),
                        pointer.address(),
                        &width.into(),
                    ) && state.resources().permits_memory_read(
                        pointer.address(),
                        width,
                        assumptions,
                    ) {
                        continue;
                    }
                    let _ = add_proof_obligation_with_context(
                        &mut path.obligations,
                        assumptions,
                        loadable(),
                        Some(context),
                    );
                }
            }
            paths
        }
        ProgramExpression::Subobject { pointer, width } => {
            evaluate_expression_value_paths(state, pointer, assumptions, budget)?
                .into_iter()
                .flat_map(|path| match path.outcome {
                    ExpressionOutcome::Value(ref value) if let Some(pointer) = value.pointer() => {
                        subobject_paths(
                            pointer.clone(),
                            *width,
                            path.facts,
                            path.obligations,
                            assumptions,
                            state,
                        )
                    }
                    ExpressionOutcome::Value(_) => vec![ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                    outcome => vec![ExpressionPath {
                        outcome: outcome.map_value(|_| unreachable!("handled value path")),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                })
                .collect()
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            evaluate_expression_value_paths(state, pointer, assumptions, budget)?
                .into_iter()
                .flat_map(|path| match path.outcome {
                    ExpressionOutcome::Value(ref value) if let Some(pointer) = value.pointer() => {
                        pointer_offset_by_bytes_paths(
                            state,
                            pointer.clone(),
                            *bytes,
                            path.facts,
                            path.obligations,
                            assumptions,
                        )
                    }
                    ExpressionOutcome::Value(_) => vec![ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                    outcome => vec![ExpressionPath {
                        outcome: outcome.map_value(|_| unreachable!("handled value path")),
                        facts: path.facts,
                        obligations: path.obligations,
                    }],
                })
                .collect()
        }
        ProgramExpression::LessThan(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::LessThan,
        )?,
        ProgramExpression::LessEqual(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::LessEqual,
        )?,
        ProgramExpression::GreaterThan(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::GreaterThan,
        )?,
        ProgramExpression::GreaterEqual(left, right) => evaluate_program_comparison_paths(
            state,
            left,
            right,
            assumptions,
            budget,
            ComparisonOperator::GreaterEqual,
        )?,
        ProgramExpression::Equal(left, right) => {
            evaluate_program_equal_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::NotEqual(left, right) => {
            evaluate_program_not_equal_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Not(expression) => {
            evaluate_program_not_paths(state, expression, assumptions, budget)?
        }
        ProgramExpression::And(left, right) => evaluate_program_logical_paths(
            LogicalConnective::And,
            state,
            left,
            right,
            assumptions,
            budget,
        )?,
        ProgramExpression::Or(left, right) => evaluate_program_logical_paths(
            LogicalConnective::Or,
            state,
            left,
            right,
            assumptions,
            budget,
        )?,
        ProgramExpression::Add(left, right) => {
            evaluate_program_add_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Subtract(left, right) => {
            evaluate_program_subtract_paths(state, left, right, assumptions, budget)?
        }
        ProgramExpression::Multiply(left, right) => {
            binary(left, right, apply_program_multiply, budget)?
        }
        ProgramExpression::Divide(left, right) => {
            binary(left, right, apply_program_divide, budget)?
        }
        ProgramExpression::Remainder(left, right) => {
            binary(left, right, apply_program_remainder, budget)?
        }
        ProgramExpression::ShiftLeft(left, right) => {
            binary(left, right, apply_program_shift_left, budget)?
        }
        ProgramExpression::RustShiftLeft(left, right) => {
            binary(left, right, apply_rust_shift_left, budget)?
        }
        ProgramExpression::ShiftRight(left, right) => {
            binary(left, right, apply_program_shift_right, budget)?
        }
        ProgramExpression::RustShiftRight(left, right) => {
            binary(left, right, apply_rust_shift_right, budget)?
        }
        ProgramExpression::BitwiseAnd(left, right) => {
            bitwise(left, right, BitwiseOperation::And, budget)?
        }
        ProgramExpression::BitwiseOr(left, right) => {
            bitwise(left, right, BitwiseOperation::Or, budget)?
        }
        ProgramExpression::BitwiseXor(left, right) => {
            bitwise(left, right, BitwiseOperation::Xor, budget)?
        }
        ProgramExpression::BitwiseNot(expression) => {
            let mut paths = Vec::new();
            for path in evaluate_program_expression_paths(state, expression, assumptions, budget)? {
                match path.outcome {
                    ExpressionOutcome::Value(value) => paths.extend(apply_program_bitwise_not(
                        value,
                        path.facts,
                        path.obligations,
                    )),
                    _ => paths.push(path),
                }
            }
            paths
        }
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            ..
        } if let Some(element_type) = value_type.array_element_type() => {
            super::retained_expression::inline_array_address_paths(
                state,
                pointer,
                element_type,
                assumptions,
                budget,
            )?
            .into_iter()
            .map(ExpressionPath::into_native)
            .collect()
        }
        ProgramExpression::Load(_)
        | ProgramExpression::TypedLoad { .. }
        | ProgramExpression::Index(_, _) => {
            read_program_lvalue_expression_paths(state, expression, assumptions, budget)?
        }
    };
    // Check that a wide value has the declared carrier, including results
    // from calls and locals. Inspect only the root.
    for path in &mut paths {
        if let ExpressionOutcome::Value(value) = &path.outcome
            && !valid_expression_carrier(value)
        {
            path.outcome = ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch);
        }
    }
    budget.check_path_width(paths.len())?;
    for path in &paths {
        if let ExpressionOutcome::Value(value) = &path.outcome {
            crate::kernel::debug_assert_widths(
                "an evaluated expression",
                || crate::kernel::value_mismatch(value),
                value,
            );
        }
    }
    Ok(paths)
}

/// A Rust `Bool` value (Stage 5, decision D5): `expression`, a comparison,
/// `!` or connective, evaluated as the `Bool` it tests, with no path split
/// ([`ConditionValueScope`]). Its operands are evaluated as usual.
fn evaluate_bool_value_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let paths = {
        let _condition_values = ConditionValueScope::enter();
        evaluate_expression_value_paths(state, expression, assumptions, budget)?
    };
    // A Rust comparison whose operands are written without a cast compares
    // values of one type; at 8 or 16 bits it is native at that type, so the
    // promoted comparison the evaluator built is read back as it (rule K8).
    // An operand written with `as` keeps the comparison at the cast's type.
    let native_comparison = match expression {
        ProgramExpression::Equal(left, right)
        | ProgramExpression::NotEqual(left, right)
        | ProgramExpression::LessThan(left, right)
        | ProgramExpression::LessEqual(left, right)
        | ProgramExpression::GreaterThan(left, right)
        | ProgramExpression::GreaterEqual(left, right) => {
            !matches!(left.as_ref(), ProgramExpression::Cast { .. })
                && !matches!(right.as_ref(), ProgramExpression::Cast { .. })
        }
        _ => false,
    };
    Ok(paths
        .into_iter()
        .map(|path| ExpressionPath {
            outcome: match path.outcome {
                ExpressionOutcome::Value(value) => retained_program_nonzero_test(&value)
                    .map(|condition| {
                        if native_comparison
                            && let Some(narrow) = condition.native_narrow_comparison()
                        {
                            return narrow;
                        }
                        condition
                    })
                    .map(ProgramValue::of_stored_bool)
                    .map(ExpressionOutcome::Value)
                    .unwrap_or(ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)),
                outcome => outcome.map_value(|_| unreachable!("handled value path")),
            },
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect())
}

/// A Rust operator on 8- or 16-bit values (`IntegerCastMode::NarrowArithmetic`):
/// Evaluate operands in order. Most operators build a native node at
/// `target_type`. Signed division and remainder check the narrow domain
/// and retain the promoted result's conversion.
fn evaluate_narrow_arithmetic_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    target_type: ProgramType,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    use crate::kernel::MachineBinaryOp as Op;
    let format = MachineIntegerType::from_program_type(target_type)
        .filter(|format| super::operators::is_narrow_format(*format));
    let outcome = |value: Option<ProgramValue>| match value {
        Some(value) => ExpressionOutcome::Value(value),
        None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
    };
    let (op, left, right) = match expression {
        ProgramExpression::Add(left, right) => (Op::Add, left, right),
        ProgramExpression::Subtract(left, right) => (Op::Subtract, left, right),
        ProgramExpression::Multiply(left, right) => (Op::Multiply, left, right),
        ProgramExpression::BitwiseAnd(left, right) => (Op::BitwiseAnd, left, right),
        ProgramExpression::BitwiseOr(left, right) => (Op::BitwiseOr, left, right),
        ProgramExpression::BitwiseXor(left, right) => (Op::BitwiseXor, left, right),
        ProgramExpression::ShiftLeft(left, right) => (Op::ShiftLeft, left, right),
        ProgramExpression::Divide(left, right) => (Op::Divide, left, right),
        ProgramExpression::Remainder(left, right) => (Op::Remainder, left, right),
        ProgramExpression::BitwiseNot(operand) => {
            return Ok(
                evaluate_program_expression_paths(state, operand, assumptions, budget)?
                    .into_iter()
                    .map(|path| ExpressionPath {
                        outcome: match path.outcome {
                            ExpressionOutcome::Value(value) => outcome(format.and_then(|format| {
                                super::operators::native_narrow_not(format, &value)
                            })),
                            outcome => outcome,
                        },
                        ..path
                    })
                    .collect(),
            );
        }
        _ => {
            return Ok(vec![ExpressionPath {
                outcome: outcome(None),
                facts: ExecutionFacts::new(),
                obligations: Vec::new(),
            }]);
        }
    };
    evaluate_program_value_binary_paths(
        state,
        left,
        right,
        assumptions,
        budget,
        |left, right, facts, obligations| {
            if matches!(op, Op::Divide | Op::Remainder)
                && let Some(format @ (MachineIntegerType::Int8 | MachineIntegerType::Int16)) =
                    format
            {
                return super::operators::apply_rust_narrow_signed_division(
                    format,
                    op,
                    left,
                    right,
                    facts,
                    obligations,
                    assumptions,
                );
            }
            vec![ExpressionPath {
                outcome: outcome(format.and_then(|format| {
                    super::operators::native_narrow_binary(format, op, &left, &right)
                })),
                facts,
                obligations,
            }]
        },
    )
}

#[allow(clippy::too_many_arguments)] // Cast mode and pointee qualifiers are independent.
fn evaluate_program_cast_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    target_type: ProgramType,
    integer_mode: IntegerCastMode,
    pointee_struct_size: Option<u32>,
    explicit_qualification: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    if integer_mode == IntegerCastMode::BoolValue {
        return evaluate_bool_value_paths(state, expression, assumptions, budget);
    }
    if integer_mode == IntegerCastMode::NarrowArithmetic {
        return evaluate_narrow_arithmetic_paths(
            state,
            expression,
            target_type,
            assumptions,
            budget,
        );
    }
    Ok(evaluate_cast_value_paths(
        state,
        expression,
        target_type,
        integer_mode,
        pointee_struct_size,
        explicit_qualification,
        assumptions,
        budget,
    )?
    .into_iter()
    .map(ExpressionPath::into_native)
    .collect())
}

/// The cast of a thin pointer to the thin pointer type `target_type`, by the
/// rules `evaluate_cast_value_paths` applies to a native pointer operand:
/// a pointer coercion or an implicit C conversion retypes it, any other
/// pointer conversion is [`cast_pointer_value`], and a view of a struct's
/// initial member widens to the struct. `None` for a cast mode those rules
/// do not convert a pointer under.
fn thin_pointer_cast(
    pointer: &Pointer,
    target_type: ProgramType,
    integer_mode: IntegerCastMode,
    explicit_qualification: bool,
    pointee_struct_size: Option<u32>,
) -> Option<Result<Pointer, RuntimeError>> {
    let implicit = matches!(
        integer_mode,
        IntegerCastMode::CConversion | IntegerCastMode::ResultConversion
    ) && !explicit_qualification;
    let cast = if integer_mode == IntegerCastMode::PointerCoercion || implicit {
        if integer_mode != IntegerCastMode::PointerCoercion
            || !matches!(
                target_type,
                ProgramType::Pointer(interned!(ProgramType::Void))
                    | ProgramType::Pointer(interned!(ProgramType::Opaque))
            )
            || pointer.program_type().is_object_pointer()
        {
            Ok(
                if implicit && pointer.program_type() == ProgramType::Void.ptr() {
                    cast_pointer_value(pointer.clone(), target_type)
                } else {
                    pointer.clone().with_type(target_type)
                },
            )
        } else {
            Err(RuntimeError::TypeMismatch)
        }
    } else if matches!(
        integer_mode,
        IntegerCastMode::Standard
            | IntegerCastMode::CConversion
            | IntegerCastMode::ResultConversion
    ) {
        Ok(cast_pointer_value(pointer.clone(), target_type))
    } else {
        return None;
    };
    Some(cast.map(|pointer| match pointee_struct_size {
        Some(size) => struct_view_of_initial_member(pointer, size),
        None => pointer,
    }))
}

pub(super) fn evaluate_cast_value_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    target_type: ProgramType,
    integer_mode: IntegerCastMode,
    pointee_struct_size: Option<u32>,
    explicit_qualification: bool,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<ExecutionValue>>> {
    let _word_representation = target_type
        .is_thin_pointer()
        .then(|| WordRepresentationScope::enter(true));
    let mut paths = Vec::new();
    let destination = MachineIntegerType::from_program_type(target_type);
    for path in evaluate_expression_value_paths(state, expression, assumptions, budget)? {
        if let (Some(destination), ExpressionOutcome::Value(value)) = (destination, &path.outcome)
            && let Some(result) =
                crate::kernel::spec::execution_machine_cast(value, destination, integer_mode)
        {
            let result = super::retained_expression::retain_read_for_signed_widening(result);
            paths.push(path.map_value(|_| ExecutionValue::Shared(result)));
            continue;
        }
        // A retained thin pointer cast to a thin pointer type reads the
        // handle's written view; the native rules below apply unchanged.
        if target_type.is_thin_pointer()
            && !target_type.is_slice_pointer()
            && let ExpressionOutcome::Value(value) = &path.outcome
            && value.shared().is_some()
            && let Some(pointer) = value.pointer()
            && !pointer.is_wide()
            && let Some(cast) = thin_pointer_cast(
                pointer,
                target_type,
                integer_mode,
                explicit_qualification,
                pointee_struct_size,
            )
        {
            paths.push(ExpressionPath {
                outcome: match cast {
                    Ok(pointer) => ExpressionOutcome::Value(ExecutionValue::Native(
                        ProgramValue::Pointer(pointer),
                    )),
                    Err(error) => ExpressionOutcome::RuntimeError(error),
                },
                facts: path.facts,
                obligations: path.obligations,
            });
            continue;
        }
        let ExpressionPath {
            outcome,
            mut facts,
            mut obligations,
        } = path.into_native();
        // Converting a freed pointer to an integer (or to `_Bool`) uses its
        // indeterminate value; a pointer-to-pointer cast only retags it, like
        // a store. See `freed_pointer_use`.
        let outcome = match outcome {
            ExpressionOutcome::Value(value) if !target_type.is_thin_pointer() => {
                match freed_pointer_use(state, &value, assumptions).or_else(|| {
                    (target_type != ProgramType::Bool
                        && converts_possibly_ended_block(state, &value, assumptions))
                    .then_some(UndefinedBehavior::PossiblyStaleConversion)
                }) {
                    Some(undefined_behavior) => {
                        ExpressionOutcome::UndefinedBehavior(undefined_behavior)
                    }
                    None => ExpressionOutcome::Value(value),
                }
            }
            outcome => outcome,
        };
        let outcome = match outcome {
            ExpressionOutcome::Value(value) => {
                let effective_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                // A cast C source wrote, a C++20 integral conversion and a
                // Rust `as` convert modulo 2^N and owe nothing; any other
                // `Standard` cast owes the range. A modular conversion files
                // no identity with its operand: its node is the same
                // generic `Cast` a checked one builds, but nothing
                // establishes the range the identity needs.
                let conversion = if matches!(
                    integer_mode,
                    IntegerCastMode::CConversion
                        | IntegerCastMode::ResultConversion
                        | IntegerCastMode::Modulo
                ) {
                    IntegerConversion::Modular
                } else {
                    IntegerConversion::Checked
                };
                // A checked narrowing into an 8- or 16-bit type keeps its
                // operand, whose identity with the result it files below.
                let checked_source = (conversion == IntegerConversion::Checked
                    && matches!(
                        target_type,
                        ProgramType::Int8
                            | ProgramType::UInt8
                            | ProgramType::Int16
                            | ProgramType::UInt16
                    ))
                .then(|| value.clone());
                let needs_integer_origin = target_type.is_thin_pointer()
                    && value
                        .written_integer_operand()
                        .is_some_and(|(format, bits)| {
                            format.bits() == 64
                                && !lp64_cast_is_null(
                                    bits,
                                    &effective_assumptions,
                                    "no integer origin, by a fact that the word is zero",
                                )
                        });
                let integer_pointer_origin = if needs_integer_origin {
                    Some(Address::symbolic(budget.allocate_kernel_variable()?))
                } else {
                    None
                };
                let pointer_word = match &value {
                    ProgramValue::PointerInteger(record)
                        if target_type.is_thin_pointer()
                            && matches!(record.kind, PointerIntegerKind::Word { .. })
                            && !SPECIFICATION_READS.with(|depth| depth.get() > 0) =>
                    {
                        Some(record.numeric.clone())
                    }
                    _ => None,
                };
                let first_conversion_obligation = obligations.len();
                let float_to_integer =
                    matches!(value, ProgramValue::Float32(_) | ProgramValue::Float64(_))
                        && target_type.is_integer_up_to_64_bits()
                        && matches!(
                            integer_mode,
                            IntegerCastMode::Standard
                                | IntegerCastMode::CConversion
                                | IntegerCastMode::ResultConversion
                        )
                        && !SpecificationAccessScope::is_active();
                let pointer_operand = matches!(&value, ProgramValue::Pointer(_));
                let implicit_pointer_conversion = matches!(
                    integer_mode,
                    IntegerCastMode::CConversion | IntegerCastMode::ResultConversion
                ) && !explicit_qualification
                    && target_type.is_thin_pointer()
                    && matches!(&value, ProgramValue::Pointer(_));
                let coerced = if integer_mode == IntegerCastMode::PointerCoercion
                    || implicit_pointer_conversion
                {
                    match value {
                        // A coercion keeps the value; a slice's count is
                        // never dropped by one.
                        ProgramValue::Pointer(pointer) if pointer.is_wide() => {
                            Err(RuntimeError::ThinPointerRequired {
                                operation: "a pointer coercion",
                            })
                        }
                        ProgramValue::Pointer(pointer)
                            if target_type.is_thin_pointer()
                                && (integer_mode != IntegerCastMode::PointerCoercion
                                    || !matches!(
                                        target_type,
                                        ProgramType::Pointer(interned!(ProgramType::Void))
                                            | ProgramType::Pointer(interned!(ProgramType::Opaque))
                                    )
                                    || pointer.program_type().is_object_pointer()) =>
                        {
                            // Of C's implicit pointer conversions, only one
                            // from `void *` reaches a character pointer, and
                            // it forms the byte view as a written one does.
                            // A coercion lowering inserts is a retype that
                            // keeps the value.
                            Ok(ProgramValue::Pointer(
                                if implicit_pointer_conversion
                                    && pointer.program_type() == ProgramType::Void.ptr()
                                {
                                    cast_pointer_value(pointer, target_type)
                                } else {
                                    pointer.with_type(target_type)
                                },
                            ))
                        }
                        _ => Err(RuntimeError::TypeMismatch),
                    }
                } else if integer_mode == IntegerCastMode::Modulo {
                    MachineIntegerType::from_program_type(target_type)
                        .and_then(|destination| {
                            crate::kernel::machine_integer::conversion::convert_value(
                                value,
                                destination,
                            )
                        })
                        .ok_or(RuntimeError::TypeMismatch)
                } else if integer_mode == IntegerCastMode::UInt64BitsToInt64 {
                    let numeric = value.numeric_value();
                    match (target_type, numeric) {
                        (ProgramType::Int64, ProgramValue::UInt64(bits)) => {
                            let format = MachineIntegerType::Int64;
                            let retained = ExecutionValue::Native(numeric.clone());
                            crate::kernel::spec::execution_machine_cast(
                                &retained,
                                format,
                                integer_mode,
                            )
                            .and_then(|root| {
                                crate::kernel::RetainedInt64::from_operator_result(root).ok()
                            })
                            .or_else(|| bits.reinterpret_as_signed())
                            .map(ProgramValue::Int64)
                            .ok_or(RuntimeError::TypeMismatch)
                        }
                        _ => Err(RuntimeError::TypeMismatch),
                    }
                } else if target_type == ProgramType::Int32 {
                    match value {
                        value @ (ProgramValue::Int8(_)
                        | ProgramValue::Int16(_)
                        | ProgramValue::UInt8(_)
                        | ProgramValue::UInt16(_)) => {
                            promote_program_path_root(&value, MachineIntegerType::Int32)
                                .map(|root| ExecutionValue::Shared(root).into_native())
                                .ok_or(RuntimeError::TypeMismatch)
                        }
                        value => cast_program_value_to_type_with_integer_origin(
                            value,
                            target_type,
                            conversion,
                            &mut obligations,
                            &effective_assumptions,
                            integer_pointer_origin,
                        ),
                    }
                } else if target_type == ProgramType::UInt32
                    && matches!(
                        value,
                        ProgramValue::Int8(_)
                            | ProgramValue::Int16(_)
                            | ProgramValue::UInt8(_)
                            | ProgramValue::UInt16(_)
                    )
                {
                    // A narrow value's range was filed where the value was
                    // produced, in both orders for an unsigned type, so the
                    // widened word needs no fact of its own.
                    promote_program_path_root(&value, MachineIntegerType::UInt32)
                        .map(|root| ExecutionValue::Shared(root).into_native())
                        .ok_or(RuntimeError::TypeMismatch)
                } else {
                    cast_program_value_to_type_with_integer_origin(
                        value,
                        target_type,
                        conversion,
                        &mut obligations,
                        &effective_assumptions,
                        integer_pointer_origin,
                    )
                };
                if float_to_integer {
                    // Cast bounds belong to the statement's proof driver.
                    // Evaluation cannot assume them on its tentative path.
                    for obligation in &mut obligations[first_conversion_obligation..] {
                        obligation.assumable = false;
                        obligation.float_to_integer_bound = true;
                    }
                }
                if let (Some(source), Ok(converted)) = (&checked_source, &coerced) {
                    facts.extend(
                        checked_narrowing_identity(source, converted)
                            .into_iter()
                            .map(ExecutionPureFact::certified),
                    );
                }
                let coerced = coerced.and_then(|value| {
                    let (Some(word), ProgramValue::Pointer(pointer)) = (&pointer_word, &value)
                    else {
                        return Ok(value);
                    };
                    let Some(bits) =
                        crate::kernel::spec::program_value_bitvector_input(word.numeric_value())
                    else {
                        return Ok(value);
                    };
                    if effective_assumptions.decide_boolean_operand(
                        StoredConditionTerm::pointer_word_is_zero(bits).producer_view(),
                    ) == Some(true)
                    {
                        crate::kernel::fact_stability::chosen_by_facts(
                            "null pointer from a fact that the word is zero",
                        );
                        return Ok(ProgramValue::typed_pointer(Address::null(), target_type));
                    }
                    // Conversion retains the pointer's structural domain. Checks
                    // resolve complete-value bounds without rewriting the value.
                    let pointer = pointer.clone();
                    let address = super::pointer_tags::cast_tagged_address_to_pointer_view(
                        bits,
                        &effective_assumptions,
                        &mut obligations,
                        target_type,
                    )
                    .map_err(RuntimeError::PointerConversion)?;
                    // The cast keeps its own address, the word's integer
                    // address, and the carrier's provenance: facts discharge
                    // the tag obligation but never choose the address.
                    Ok(ProgramValue::Pointer(match address {
                        Some(address) => {
                            let class = pointer.object_class().or_else(|| address.object_class());
                            pointer.with_declared_object_class(class)
                        }
                        None => pointer,
                    }))
                });
                // A C conversion, a C++20 integral conversion or a Rust `as`
                // into a narrow type lands in that type's range whatever its
                // operand; file the range where the value is produced, as a
                // narrow read does.
                if let Ok(value) = &coerced
                    && matches!(
                        integer_mode,
                        IntegerCastMode::CConversion
                            | IntegerCastMode::ResultConversion
                            | IntegerCastMode::Modulo
                    )
                    && crate::kernel::program_narrow_integer_range(value).is_some_and(
                        |(operand, _, _)| {
                            matches!(operand.cast(), Some((MachineCastSpelling::Generic, ..)))
                        },
                    )
                {
                    add_narrow_integer_range_execution_pure_facts(&mut facts, assumptions, value);
                }
                let coerced = match (coerced, pointee_struct_size) {
                    (Ok(ProgramValue::Pointer(pointer)), Some(size)) if pointer_operand => Ok(
                        ProgramValue::Pointer(struct_view_of_initial_member(pointer, size)),
                    ),
                    (coerced, _) => coerced,
                };
                match coerced {
                    Ok(value) => {
                        // A cast the source wrote yields exactly the
                        // destination's qualification. Any other cast keeps
                        // a const source view. Neither affects whether the
                        // storage itself may be written.
                        ExpressionOutcome::Value(value)
                    }
                    Err(RuntimeError::TypeMismatch) if float_to_integer => {
                        ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::FloatToIntegerOutOfRange,
                        )
                    }
                    Err(error) => ExpressionOutcome::RuntimeError(error),
                }
            }
            ExpressionOutcome::UndefinedBehavior(error) => {
                ExpressionOutcome::UndefinedBehavior(error)
            }
            ExpressionOutcome::RuntimeError(error) => ExpressionOutcome::RuntimeError(error),
        };
        paths.push(ExpressionPath {
            outcome: outcome.map_value(ExecutionValue::Native),
            facts,
            obligations,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn evaluate_program_float_classification_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    classification: FloatClassification,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for path in evaluate_expression_value_paths(state, expression, assumptions, budget)? {
        match path.outcome {
            ExpressionOutcome::Value(ref value)
                if let Some(classified) = value.classify_float(classification) =>
            {
                let condition = StoredConditionTerm::from_root(classified)
                    .expect("float classification is Boolean");
                paths.extend(condition_as_program_int32_paths(
                    condition,
                    path.facts,
                    path.obligations,
                    assumptions,
                ));
            }
            ExpressionOutcome::Value(_) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                facts: path.facts,
                obligations: path.obligations,
            }),
            _ => paths.push(path.into_native()),
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// An enum value of `variant` built from `fields`, evaluated in order. Each
/// field must have its declared type: the frontend's types are checked, not
/// trusted.
pub(super) fn evaluate_program_enum_construct_paths(
    state: &ExecutionState,
    enum_type: TypeParameterName,
    variant: &str,
    fields: &[ProgramExpression],
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<crate::kernel::execution_value::ExecutionValue>>> {
    let algebraic_type = enum_type.algebraic_type();
    let declared = crate::kernel::KernelConstructor::select(&algebraic_type, variant, fields.len());
    let mut paths = Vec::new();
    for mut path in crate::kernel::functions::evaluate_retained_program_arguments_paths(
        state,
        fields,
        assumptions,
        budget,
        None,
    )? {
        let outcome = match path.outcome {
            Some(FunctionOutcome::UndefinedBehavior(error)) => {
                ExpressionOutcome::UndefinedBehavior(error)
            }
            Some(FunctionOutcome::RuntimeError(error)) => ExpressionOutcome::RuntimeError(error),
            Some(_) => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
            None => match declared.clone().and_then(|mut constructor| {
                for value in path.values {
                    let root = retained_enum_field_value(constructor.next_field()?, value)?;
                    // A nominal pointer payload has the same domain as
                    // a written constructor. Attach the obligation to the
                    // path that initializes this particular field.
                    constructor.push(root, |original, class, _| {
                        path.obligations.push(ProofObligation::evaluation_domain(
                            crate::kernel::object_types::checked_call_type_fact(
                                &ProgramValue::Pointer(original.clone()),
                                class,
                            ),
                        ));
                        Some(())
                    })?;
                }
                constructor.finish()
            }) {
                Some(constructor) => ExpressionOutcome::Value(constructor.into_term().into()),
                _ => ExpressionOutcome::RuntimeError(RuntimeError::EnumVariant(format!(
                    "`{}::{variant}` is not a variant of these field types",
                    algebraic_type.name()
                ))),
            },
        };
        paths.push(ExpressionPath {
            outcome,
            facts: path.facts,
            obligations: path.obligations,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// A projection evaluates its operand once. Its exhaustive match is one
/// value, with the operand's path and any constructor obligations intact.
pub(super) fn evaluate_program_enum_project_paths(
    state: &ExecutionState,
    projection: &crate::kernel::EnumProjection,
    operand: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<crate::kernel::execution_value::ExecutionValue>>> {
    let mut paths = super::retained_expression::evaluate_expression_value_paths(
        state,
        operand,
        assumptions,
        budget,
    )?;
    for path in &mut paths {
        if let ExpressionOutcome::Value(value) = &path.outcome {
            path.outcome = match crate::kernel::spec::project_enum(
                state,
                projection,
                value,
                assumptions,
                budget,
            )? {
                Some(result) => {
                    path.obligations.extend(result.obligations);
                    ExpressionOutcome::Value(result.value)
                }
                None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
            };
        }
    }
    Ok(paths)
}

/// Evaluate the promoted expression exactly once. Preserve its path,
/// definedness obligations and pointer identity, using the same projection
/// from a source value to a logical field as an ordinary constructor.
pub(super) fn evaluate_program_pack_paths(
    state: &ExecutionState,
    observation: &crate::kernel::AlgebraicType,
    value: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<crate::kernel::execution_value::ExecutionValue>>> {
    use crate::kernel::{AlgebraicType, PackageOperation};
    let mut paths = super::retained_expression::evaluate_expression_value_paths(
        state,
        value,
        assumptions,
        budget,
    )?;
    let operation = PackageOperation::Pack(observation.clone());
    for path in &mut paths {
        if let ExpressionOutcome::Value(value) = &path.outcome {
            let package = observation
                .package_target()
                .and_then(|ty| retained_enum_field_value(ty, value.clone()))
                .and_then(|payload| {
                    KernelTerm::package(&AlgebraicType::any(), &operation, payload)
                });
            path.outcome = match package {
                Some(package) => ExpressionOutcome::Value(package.into()),
                None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
            };
        }
    }
    Ok(paths)
}

/// Preserve the selected field's root, while retaining the native distinction
/// between logical algebraic fields and program-carried type parameters.
fn retained_enum_field_value(
    declared: &AlgebraicValueType,
    value: crate::kernel::execution_value::ExecutionValue,
) -> Option<KernelTerm> {
    use crate::kernel::execution_value::ExecutionValue;

    // A logical field holds the value's mathematical observation, never a C
    // representation record: a 64-bit C integer that may carry pointer
    // provenance is stored as the plain `int64` a Click expression writes,
    // so the constructor a C call builds is the one a proof writes.
    if matches!(declared, AlgebraicValueType::Program(_)) {
        let written = match &value {
            ExecutionValue::Native(value) => Some(value),
            ExecutionValue::Shared(root)
                if matches!(
                    root.node(),
                    KernelTermNode::NativeDescriptor(_)
                        | KernelTermNode::CallArgument(_)
                        | KernelTermNode::ObservedArgument(_)
                ) =>
            {
                match root.written_argument() {
                    Some(crate::kernel::program_argument!(value)) => Some(value),
                    _ => None,
                }
            }
            ExecutionValue::Shared(_) => None,
        };
        if let Some(value @ ProgramValue::PointerInteger(_)) = written {
            return Some(KernelTermImport::default().program_value(value.numeric_value()));
        }
    }
    match declared {
        // A C local of a nested enum type holds the logical operand in a
        // program envelope. A declared program parameter keeps the envelope.
        AlgebraicValueType::Application(_) => value.algebraic(),
        AlgebraicValueType::Program(ProgramType::Parameter(_)) => {
            value.algebraic().map(KernelTerm::program_parameter)
        }
        AlgebraicValueType::Program(_) | AlgebraicValueType::ObjectPointer(..) => {
            Some(value.common_operand())
        }
        _ => None,
    }
}

/// Field `index` of an enum value. The value must be a constructor of
/// `variant`: a `match` arm makes the value it matches one, so a field a
/// Rust arm reads is always that arm's. Anything else is refused rather than
/// given an unconstrained value.
pub(super) fn evaluate_program_enum_field_paths(
    state: &ExecutionState,
    value: &ProgramExpression,
    variant: &str,
    index: usize,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath<crate::kernel::execution_value::ExecutionValue>>> {
    use crate::kernel::execution_value::ExecutionValue;

    let mut paths = Vec::new();
    for path in super::retained_expression::evaluate_expression_value_paths(
        state,
        value,
        assumptions,
        budget,
    )? {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = path;
        if let ExpressionOutcome::Value(value) = &outcome
            && let Some(root) = value.shared()
            && let KernelTermNode::Constructor(constructor) = root.node()
        {
            let outcome = if constructor.variant != variant {
                ExpressionOutcome::RuntimeError(RuntimeError::EnumVariant(format!(
                    "a field of `{}::{variant}` is read from a value not known to be that variant",
                    constructor.algebraic_type.name()
                )))
            } else if let Some(field) = constructor.field(variant, index) {
                if field.ty() == &KernelType::Integer {
                    ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
                } else if let Some(read) = field
                    .written_machine_slot()
                    .and_then(|slot| slot.written_operand_root())
                    .filter(|read| {
                        read.ty() == field.ty()
                            && matches!(read.node(), KernelTermNode::MemoryLoad { .. })
                    })
                {
                    // The slot already owns the selected read and its carrier.
                    ExpressionOutcome::Value(read.clone().into())
                } else if let KernelTermNode::ImportedScalar(input) = field.node()
                    && let Some((carrier, read)) = input.exact_machine_read()
                {
                    ExpressionOutcome::Value(read.producer(carrier).into())
                } else if field.requires_native_argument_input()
                    && !matches!(field.node(), KernelTermNode::ImportedScalar(input)
                        if crate::kernel::KernelFloatType::from_program_type(input.carrier()).is_some())
                {
                    let value = field.program_value_output().expect("program enum field");
                    ExpressionOutcome::Value(ExecutionValue::retain_native(value.into_owned()))
                } else {
                    ExpressionOutcome::Value(field.clone().into())
                }
            } else {
                ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
            };
            paths.push(ExpressionPath {
                outcome,
                facts,
                obligations,
            });
            continue;
        }
        // Only algebraic scrutinees need a constructor witness. Inspect the
        // retained carrier before opening its algebraic compatibility view.
        let outcome = match outcome {
            ExpressionOutcome::Value(value) => {
                let term = match &value {
                    ExecutionValue::Native(ProgramValue::Parameter(term)) => Some(term.as_ref()),
                    ExecutionValue::Shared(root) => match root.ty() {
                        KernelType::Algebraic(_) => root.algebraic_native_term(),
                        KernelType::Program(ProgramType::Parameter(_)) => match root.node() {
                            KernelTermNode::ProgramParameter { operand } => {
                                operand.algebraic_native_term()
                            }
                            _ => match root.written_argument() {
                                Some(
                                    crate::kernel::program_argument!(
                                        ProgramValue::Parameter(term,)
                                    ),
                                ) => Some(term.as_ref()),
                                _ => None,
                            },
                        },
                        _ => None,
                    },
                    _ => None,
                };
                let Some(term) = term else {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts,
                        obligations,
                    });
                    continue;
                };
                let known = known_enum_constructor(term, &facts, assumptions);
                // A value of a type of one variant, as a tuple is, is always
                // that variant: its field is the projection match, as a
                // contract's `t.0` is.
                if known.is_none()
                    && !term.algebraic_type.is_rigid()
                    && matches!(term.algebraic_type.variants(), [only] if only.name == variant)
                    && let Some(field) = crate::kernel::spec::one_variant_field_match(
                        state,
                        term,
                        index,
                        assumptions,
                        budget,
                    )?
                {
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::Value(field),
                        facts,
                        obligations,
                    });
                    continue;
                }
                match &known.as_ref().unwrap_or(term).node {
                    AlgebraicTermNode::Constructor {
                        variant: actual,
                        fields,
                    } if actual == variant => enum_constructor_field(fields.get(index)),
                    _ => ExpressionOutcome::RuntimeError(RuntimeError::EnumVariant(format!(
                        "a field of `{}::{variant}` is read from a value not known to be that variant",
                        term.algebraic_type.name()
                    ))),
                }
            }
            outcome => outcome,
        };
        paths.push(ExpressionPath {
            outcome,
            facts,
            obligations,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// A selected constructor field is a program value or a nested enum value.
fn enum_constructor_field(
    field: Option<&AlgebraicValue>,
) -> ExpressionOutcome<crate::kernel::execution_value::ExecutionValue> {
    use crate::kernel::execution_value::ExecutionValue;

    match field {
        Some(AlgebraicValue::Program(field)) => {
            ExpressionOutcome::Value(ExecutionValue::retain_native(field.clone()))
        }
        Some(AlgebraicValue::Algebraic(field)) => {
            ExpressionOutcome::Value(KernelTermImport::default().algebraic(field).into())
        }
        _ => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
    }
}

/// The constructor `term` is known to be: itself, or one the facts equate
/// it to. Reads the path's own facts and the context's index; never
/// rebuilds a context.
pub(in crate::kernel) fn known_enum_constructor(
    term: &AlgebraicTerm,
    facts: &ExecutionFacts,
    assumptions: &PureFactContext,
) -> Option<AlgebraicTerm> {
    if matches!(term.node, AlgebraicTermNode::Constructor { .. }) {
        return Some(term.clone());
    }
    facts
        .fact_iter()
        .find_map(|fact| match fact.proposition() {
            Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right))
                if left.old_form() == term
                    && matches!(right.old_form().node, AlgebraicTermNode::Constructor { .. }) =>
            {
                Some(right.old_form().clone())
            }
            _ => None,
        })
        .or_else(|| assumptions.known_algebraic_constructor(term))
}

/// One path per variant `term` can still be, each with the constructor it
/// is: the known one alone, or a constructor of fresh fields, ranged over
/// their types, with the equation a proof `match` arm states as a path
/// fact. Variants the facts refute get no path.
pub(in crate::kernel) fn enum_variant_paths(
    term: &AlgebraicTerm,
    facts: &ExecutionFacts,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Result<Vec<(AlgebraicTerm, ExecutionFacts)>, RuntimeError>> {
    if let Some(known) = known_enum_constructor(term, facts, assumptions) {
        return Ok(Ok(vec![(known, facts.clone())]));
    }
    let mut paths = Vec::new();
    for variant in term.algebraic_type.variants().iter() {
        let mut fields = Vec::with_capacity(variant.fields.len());
        for field in &variant.fields {
            let variable = budget.allocate_kernel_variable()?;
            // A nested enum field is a fresh value of that enum.
            if let AlgebraicValueType::Application(_) = field
                && let Some(nested) = term.algebraic_type.resolve_nested_type(field)
            {
                fields.push(AlgebraicValue::Algebraic(AlgebraicTerm {
                    algebraic_type: nested,
                    node: AlgebraicTermNode::Variable(variable),
                }));
                continue;
            }
            let Some(value) = field.symbolic_program_value(variable) else {
                return Ok(Err(RuntimeError::EnumVariant(format!(
                    "`{}::{}` has a field that is not a C value",
                    term.algebraic_type.name(),
                    variant.name
                ))));
            };
            fields.push(AlgebraicValue::Program(value));
        }
        let mut case_facts = facts.clone();
        // A fresh narrow field ranges over its type's values only.
        for field in &fields {
            if let AlgebraicValue::Program(value) = field {
                add_narrow_integer_range_execution_pure_facts(&mut case_facts, assumptions, value);
            }
        }
        let constructor = AlgebraicTerm {
            algebraic_type: term.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: variant.name.clone(),
                fields,
            },
        };
        let condition = StoredConditionTerm::algebraic_equal(term, &constructor);
        match crate::kernel::reasoning::decide_stored_with_facts(
            assumptions,
            &case_facts,
            &condition,
        ) {
            Some(false) => continue,
            Some(true) => {}
            None => {
                if add_path_fact(
                    &mut case_facts,
                    assumptions,
                    Proposition::Equal(
                        Term::Algebraic(term.clone().into()),
                        Term::Algebraic(constructor.clone().into()),
                    ),
                )
                .is_none()
                {
                    continue;
                }
            }
        }
        paths.push((constructor, case_facts));
    }
    Ok(Ok(paths))
}

/// `term is variant` as one `Bool`, without splitting `term` into its
/// variants: beside a live state a split cannot invent the fields' witnesses
/// ([`ExecutionBudget::beside_live_state`]). A variant without fields is the
/// equation with its constructor; when every other variant is without
/// fields, as `Option::Some` is, it is unequal to each of theirs. `None` for
/// a type with two variants that carry fields, whose test is a match
/// ([`crate::kernel::spec::variant_test_match`]).
fn enum_is_without_witnesses(term: &AlgebraicTerm, variant: &str) -> Option<StoredConditionTerm> {
    let equals = |name: &str| {
        StoredConditionTerm::algebraic_equal(
            term,
            &AlgebraicTerm {
                algebraic_type: term.algebraic_type.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: name.to_owned(),
                    fields: vec![],
                },
            },
        )
    };
    let variants = &term.algebraic_type.variants();
    let tested = variants.iter().find(|schema| schema.name == variant)?;
    if tested.fields.is_empty() {
        return Some(equals(variant));
    }
    let others = variants.iter().filter(|schema| schema.name != variant);
    if others.clone().any(|schema| !schema.fields.is_empty()) {
        return None;
    }
    let yes = KernelTerm::boolean_literal(true);
    let no = KernelTerm::boolean_literal(false);
    let excluded = others.fold(yes, |all, schema| {
        KernelTerm::boolean_if([
            all,
            equals(&schema.name).negated().kernel_operand(),
            no.clone(),
        ])
    });
    StoredConditionTerm::from_root(excluded)
}

/// A component of the slice `slice` evaluates to, read in place as the spec
/// operations read it (`design/rust-slice-values.md`, step 3): `s.len()` or
/// `s.as_ptr()` of any wide pointer, with no fact read. A thin pointer or a
/// scalar is refused, naming `operation`.
fn evaluate_program_slice_component_paths(
    state: &ExecutionState,
    slice: &ProgramExpression,
    operation: &'static str,
    component: impl Fn(&Pointer) -> Option<ProgramValue>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        evaluate_expression_value_paths(state, slice, assumptions, budget)?
            .into_iter()
            .map(|path| ExpressionPath {
                outcome: match path.outcome {
                    ExpressionOutcome::Value(value) => match value.pointer() {
                        Some(slice) if slice.is_wide() => match component(slice) {
                            Some(value) => ExpressionOutcome::Value(value),
                            None => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        },
                        _ => ExpressionOutcome::RuntimeError(RuntimeError::SliceTypeMismatch {
                            operation,
                        }),
                    },
                    outcome => outcome.map_value(|_| unreachable!("handled value path")),
                },
                facts: path.facts,
                obligations: path.obligations,
            })
            .collect(),
    )
}

/// `value is variant` as a `bool`, on each path [`enum_variant_paths`]
/// splits `value` into.
fn evaluate_program_enum_is_paths(
    state: &ExecutionState,
    value: &ProgramExpression,
    variant: &str,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for path in evaluate_expression_value_paths(state, value, assumptions, budget)? {
        let ExpressionPath {
            outcome,
            facts,
            obligations,
        } = path;
        if let ExpressionOutcome::Value(value) = &outcome
            && value.shared().is_some()
            && let Some(root) = value.algebraic()
            && let KernelTermNode::Constructor(constructor) = root.node()
            && !constructor.algebraic_type.is_rigid()
        {
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::Value(ProgramValue::bool_constant(
                    constructor.variant == variant,
                )),
                facts,
                obligations,
            });
            continue;
        }
        let term = match outcome.map_value(|value| {
            matches!(value.program_type(), ProgramType::Parameter(_)).then(|| value.into_native())
        }) {
            ExpressionOutcome::Value(Some(ProgramValue::Parameter(term)))
                if !term.algebraic_type.is_rigid() =>
            {
                term
            }
            ExpressionOutcome::Value(_) => {
                paths.push(ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    facts,
                    obligations,
                });
                continue;
            }
            error => {
                paths.push(ExpressionPath {
                    outcome: error.map_value(|_| unreachable!("value outcomes were handled")),
                    facts,
                    obligations,
                });
                continue;
            }
        };
        if budget.refuses_execution_identities()
            && known_enum_constructor(&term, &facts, assumptions).is_none()
            && let Some(test) = match enum_is_without_witnesses(&term, variant) {
                Some(test) => Some(ProgramValue::of_stored_bool(test)),
                None => crate::kernel::spec::variant_test_match(
                    state,
                    &term,
                    variant,
                    assumptions,
                    budget,
                )?
                .map(ExecutionValue::into_native),
            }
        {
            paths.push(ExpressionPath {
                outcome: ExpressionOutcome::Value(test),
                facts,
                obligations,
            });
            continue;
        }
        match enum_variant_paths(&term, &facts, assumptions, budget)? {
            Ok(cases) => {
                for (constructor, case_facts) in cases {
                    let AlgebraicTermNode::Constructor {
                        variant: actual, ..
                    } = &constructor.node
                    else {
                        unreachable!("variant paths carry constructors");
                    };
                    paths.push(ExpressionPath {
                        outcome: ExpressionOutcome::Value(ProgramValue::bool_constant(
                            actual == variant,
                        )),
                        facts: case_facts,
                        obligations: obligations.clone(),
                    });
                }
            }
            Err(error) => paths.push(ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts,
                obligations,
            }),
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

impl TruthinessPath {
    pub(super) fn merge_branch<V>(
        &self,
        mut path: ExpressionPath<V>,
        assumptions: &PureFactContext,
    ) -> Option<ExpressionPath<V>> {
        guard_conditional_arithmetic(&self.facts, &mut path.obligations);
        (path.facts, path.obligations) = merge_execution_pure_facts_and_obligations(
            &self.facts,
            &self.obligations,
            &path.facts,
            &path.obligations,
            assumptions,
        )?;
        Some(path)
    }
}

fn evaluate_program_conditional_paths(
    state: &ExecutionState,
    condition: &ProgramExpression,
    then_branch: &ProgramExpression,
    else_branch: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for condition_path in evaluate_program_condition_paths(state, condition, assumptions, budget)? {
        let ExpressionOutcome::Value(value) = condition_path.outcome else {
            paths.push(condition_path);
            continue;
        };

        for truthiness in program_truthiness_paths(
            value,
            condition_path.facts,
            condition_path.obligations,
            assumptions,
        ) {
            let branch = if truthiness.is_true {
                then_branch
            } else {
                else_branch
            };
            let branch_assumptions = assumptions_with_path_context(
                assumptions,
                &truthiness.facts,
                &truthiness.obligations,
            );
            for branch_path in evaluate_conditional_operand(|| {
                evaluate_program_expression_paths(state, branch, &branch_assumptions, budget)
            })? {
                if let Some(path) = truthiness.merge_branch(branch_path, assumptions) {
                    paths.push(path);
                }
            }
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(in crate::kernel) fn evaluate_program_lvalue_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<LValuePath>> {
    evaluate_program_lvalue_paths_with_bounds(
        state,
        expression,
        assumptions,
        budget,
        retained_expression::PointerResultUse::Access,
    )
}

pub(super) fn evaluate_program_lvalue_paths_with_bounds(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
    result_use: retained_expression::PointerResultUse,
) -> ExecutionResult<Vec<LValuePath>> {
    budget.consume_expression_step()?;
    let paths = match expression {
        ProgramExpression::Variable(name) => vec![LValuePath {
            outcome: match state.locals.binding(name) {
                Some(LocalBinding::Object {
                    program_type,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                    ..
                })
                | Some(LocalBinding::UninitializedObject {
                    program_type,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                    ..
                }) => {
                    let lvalue = LValue::local_with_qualifiers(
                        name.clone(),
                        *program_type,
                        *volatile,
                        *pointee_volatile,
                    )
                    .with_constant(*constant)
                    .with_pointee_constant(*pointee_constant);
                    LValueOutcome::LValue(lvalue)
                }
                Some(LocalBinding::GlobalObject {
                    program_type,
                    slot,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                    ..
                }) => LValueOutcome::LValue(
                    LValue::memory_with_qualifiers(
                        slot.clone(),
                        *program_type,
                        *volatile,
                        *pointee_volatile,
                    )
                    .with_constant(*constant)
                    .with_pointee_constant(*pointee_constant),
                ),
                Some(LocalBinding::ArrayObject { .. }) => {
                    LValueOutcome::RuntimeError(RuntimeError::TypeMismatch)
                }
                Some(LocalBinding::AggregateObject { layout, .. }) => {
                    LValueOutcome::LValue(LValue::local(name.clone(), layout.program_type()))
                }
                None => match name.static_id().and_then(|id| id.metadata()) {
                    Some(metadata) if metadata.program_type.array_length().is_none() => {
                        LValueOutcome::LValue(
                            LValue::memory_with_qualifiers(
                                SymbolicMemory::global_pointer(name),
                                metadata.program_type,
                                metadata.volatile,
                                metadata.pointee_volatile,
                            )
                            .with_constant(metadata.constant)
                            .with_pointee_constant(metadata.pointee_constant),
                        )
                    }
                    Some(_) => LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    None => {
                        LValueOutcome::RuntimeError(RuntimeError::UnboundVariable(name.to_string()))
                    }
                },
            },
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
        ProgramExpression::Load(pointer_expression)
        | ProgramExpression::TypedLoad {
            pointer: pointer_expression,
            ..
        } => {
            let (value_type, volatile, pointee_constant, access_class) =
                if let ProgramExpression::TypedLoad {
                    value_type,
                    volatile,
                    pointee_constant,
                    access_class,
                    ..
                } = expression
                {
                    (
                        *value_type,
                        *volatile,
                        *pointee_constant,
                        access_class.clone(),
                    )
                } else {
                    let Some(value_type) =
                        program_expression_pointee_type(state, pointer_expression)
                    else {
                        return Ok(vec![LValuePath {
                            outcome: LValueOutcome::RuntimeError(
                                RuntimeError::IndeterminatePointeeType,
                            ),
                            facts: Vec::new().into(),
                            obligations: Vec::new(),
                        }]);
                    };
                    (value_type, false, false, None)
                };
            let access_class = access_class.or_else(|| CAccessClass::of_kernel_type(value_type));
            let mut paths = Vec::new();
            for pointer_path in retained_expression::evaluate_access_address_paths(
                state,
                pointer_expression,
                result_use,
                assumptions,
                budget,
            )? {
                let outcome = match pointer_path
                    .outcome
                    .map_value(|value| value.pointer().cloned())
                {
                    // A slice's elements are read through its thin data pointer.
                    ExpressionOutcome::Value(Some(pointer)) if pointer.is_wide() => {
                        LValueOutcome::RuntimeError(RuntimeError::ThinPointerRequired {
                            operation: "a dereference",
                        })
                    }
                    ExpressionOutcome::Value(Some(pointer)) => LValueOutcome::LValue(
                        LValue::memory_with_volatile(
                            pointer.address().clone(),
                            value_type,
                            volatile,
                        )
                        .with_pointee_constant(pointee_constant)
                        .with_bounds_of(&pointer)
                        .with_access_class(access_class.clone()),
                    ),
                    ExpressionOutcome::Value(None) => {
                        LValueOutcome::RuntimeError(RuntimeError::TypeMismatch)
                    }
                    ExpressionOutcome::UndefinedBehavior(error) => {
                        LValueOutcome::UndefinedBehavior(address_undefined_behavior(error))
                    }
                    ExpressionOutcome::RuntimeError(error) => LValueOutcome::RuntimeError(error),
                };
                paths.push(LValuePath {
                    outcome,
                    facts: pointer_path.facts,
                    obligations: pointer_path.obligations,
                });
            }
            paths
        }
        ProgramExpression::Index(base, index) => {
            let Some(value_type) = program_expression_pointee_type(state, base) else {
                return Ok(vec![LValuePath {
                    outcome: LValueOutcome::RuntimeError(RuntimeError::IndeterminatePointeeType),
                    facts: Vec::new().into(),
                    obligations: Vec::new(),
                }]);
            };
            let mut paths = Vec::new();
            let pointer_paths =
                if !matches!(result_use, retained_expression::PointerResultUse::Access) {
                    retained_expression::evaluate_index_address_paths(
                        state,
                        expression,
                        [base, index],
                        result_use,
                        assumptions,
                        budget,
                    )?
                } else {
                    evaluate_program_add_paths(state, base, index, assumptions, budget)?
                };
            for pointer_path in pointer_paths {
                paths.push(match pointer_path.outcome {
                    ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) => LValuePath {
                        outcome: LValueOutcome::LValue(
                            LValue::memory_with_volatile(
                                pointer.address().clone(),
                                value_type,
                                false,
                            )
                            .with_bounds_of(&pointer)
                            .with_access_class(CAccessClass::of_kernel_type(value_type)),
                        ),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::Value(_) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::UndefinedBehavior(undefined_behavior) => LValuePath {
                        outcome: LValueOutcome::UndefinedBehavior(address_undefined_behavior(
                            undefined_behavior,
                        )),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                    ExpressionOutcome::RuntimeError(error) => LValuePath {
                        outcome: LValueOutcome::RuntimeError(error),
                        facts: pointer_path.facts,
                        obligations: pointer_path.obligations,
                    },
                });
            }
            paths
        }
        _ => vec![LValuePath {
            outcome: LValueOutcome::RuntimeError(RuntimeError::TypeMismatch),
            facts: Vec::new().into(),
            obligations: Vec::new(),
        }],
    };
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// `p[i]` offsets `p` before it accesses the object. For a pointer to an ended
/// local, the access is what the reader wrote, so it is what is refused.
fn address_undefined_behavior(error: UndefinedBehavior) -> UndefinedBehavior {
    match error {
        UndefinedBehavior::EndedLocalPointerUse => UndefinedBehavior::InvalidMemory,
        error => error,
    }
}

pub(in crate::kernel) fn read_program_lvalue_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    Ok(
        read_retained_lvalue_expression_paths(state, expression, assumptions, budget)?
            .into_iter()
            .map(ExecutionValuePath::into_native)
            .collect(),
    )
}

fn retained_value_accepted(ty: ProgramType, value: &ExecutionValue) -> bool {
    if value.shared().is_some() && value.program_type().is_bool_or_numeric_up_to_64_bits() {
        return value.program_type() == ty;
    }
    if (ty.is_pointer())
        && let Some(pointer) = value.pointer()
    {
        return ty.accepts_pointer(pointer);
    }
    ty.accepts(&value.native())
}

pub(in crate::kernel) fn read_retained_lvalue_expression_paths(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    // The interface supplies this const object's value at every program
    // point. Call frames may forget cells, but cannot change that value.
    if let ProgramExpression::Variable(name) = expression
        && let Some(LocalBinding::GlobalObject {
            library_value: Some(value),
            ..
        }) = state.locals.binding(name)
    {
        budget.consume_expression_step()?;
        budget.check_path_width(1)?;
        let value = value.clone().into_value();
        let mut facts = ExecutionFacts::new();
        add_retained_local_range_facts(&mut facts, assumptions, &value);
        return Ok(vec![ExecutionValuePath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations: Vec::new(),
        }]);
    }
    let source = match expression {
        ProgramExpression::TypedLoad { source, .. } => source.as_ref(),
        _ => None,
    };
    let bounds = retains_written_statement_domains(assumptions)
        .then(|| indexed_access_bounds(state, expression, IndexedAccess::Read))
        .flatten();
    let conditional_context = bounds.as_ref().map(|[lower, upper]| {
        assumptions
            .clone()
            .assume_proposition(lower.clone())
            .assume_proposition(upper.clone())
    });
    let assumptions = conditional_context.as_ref().unwrap_or(assumptions);
    let result_use = if bounds.is_none() && retains_written_statement_domains(assumptions) {
        retained_expression::PointerResultUse::IndexedRead
    } else {
        retained_expression::PointerResultUse::Access
    };
    let mut paths = Vec::new();
    for lvalue_path in evaluate_program_lvalue_paths_with_bounds(
        state,
        expression,
        assumptions,
        budget,
        result_use,
    )? {
        paths.extend(read_retained_lvalue_paths(
            state,
            lvalue_path.outcome,
            lvalue_path.facts,
            lvalue_path.obligations,
            source,
            assumptions,
            budget,
        )?);
    }
    if let Some(bounds) = bounds {
        let requirement = indexed_read_requirement(bounds);
        for path in &mut paths {
            path.obligations.push(requirement.clone());
        }
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(super) fn indexed_read_requirement([lower, upper]: [Proposition; 2]) -> ProofObligation {
    ProofObligation::verification_condition(Proposition::And(Box::new(lower), Box::new(upper)))
        .with_context("indexed read requires an in-bounds index")
        .with_statement_entry_required(true)
}

#[derive(Clone, Copy)]
pub(super) enum IndexedAccess {
    Read,
    WrittenStore,
    ImplicitStore,
}

/// Bounds for a signed index into a directly held array. The written base
/// identifies its range before any facts are consulted. Execution separately
/// checks the chosen storage, provenance, and access permission.
pub(super) fn indexed_access_bounds(
    state: &ExecutionState,
    target: &ProgramExpression,
    access: IndexedAccess,
) -> Option<[Proposition; 2]> {
    indexed_access_plan(state, target, access)?.bounds
}

struct IndexedAccessPlan<'a> {
    bounds: Option<[Proposition; 2]>,
    storage: IndexedStorage<'a>,
    index: KernelTerm,
    element_type: ProgramType,
}

enum IndexedStorage<'a> {
    LocalArray(&'a Address),
    HeldRange {
        base: &'a Pointer,
        range: &'a MemoryRange,
        wide: bool,
    },
}

/// The subscript and directly held byte range of a checked access.
pub(super) fn byte_access<'a>(
    state: &'a ExecutionState,
    target: &ProgramExpression,
    access: IndexedAccess,
) -> Option<(&'a Pointer, &'a MemoryRange, KernelTerm)> {
    let plan = indexed_access_plan(state, target, access)?;
    let IndexedStorage::HeldRange {
        base,
        range,
        wide: true,
    } = plan.storage
    else {
        return None;
    };
    (plan.element_type == ProgramType::UInt8).then_some((base, range, plan.index))
}

pub(super) fn has_written_indexed_read_plan(
    state: &ExecutionState,
    target: &ProgramExpression,
) -> bool {
    indexed_access_plan(state, target, IndexedAccess::Read).is_some()
}

/// Prepare a guarded arm's conditions without fetching the selected element.
pub(super) fn prepare_indexed_read_requirements(
    state: &ExecutionState,
    target: &ProgramExpression,
) -> Option<Vec<ProofObligation>> {
    let plan = indexed_access_plan(state, target, IndexedAccess::Read)?;
    let (base, wide) = match plan.storage {
        IndexedStorage::LocalArray(slot) => (slot, false),
        // The read itself says what these bytes owe.
        IndexedStorage::HeldRange { range, .. } if range.promises_no_value => return None,
        IndexedStorage::HeldRange { base, wide, .. } => (base.address(), wide),
    };
    let address = base.offset_by_typed_elements(
        MachineOperandView::Shared(&plan.index),
        plan.element_type.byte_width(),
        wide,
        wide,
    );
    let mut requirements = Vec::new();
    requirements.extend(super::memory_loads::written_initialization_requirement(
        state.memory(),
        state.path_link(),
        &address,
        plan.element_type,
    ));
    requirements.extend(plan.bounds.map(indexed_read_requirement));
    Some(requirements)
}

fn indexed_access_plan<'a>(
    state: &'a ExecutionState,
    target: &ProgramExpression,
    access: IndexedAccess,
) -> Option<IndexedAccessPlan<'a>> {
    let implicit = matches!(access, IndexedAccess::ImplicitStore);
    let (base, index) = match target {
        ProgramExpression::Index(base, index) if !implicit => (base.as_ref(), index.as_ref()),
        ProgramExpression::Load(pointer) | ProgramExpression::TypedLoad { pointer, .. } => {
            let ProgramExpression::Add(base, index) = pointer.as_ref() else {
                return None;
            };
            (base.as_ref(), index.as_ref())
        }
        _ => return None,
    };
    let ProgramExpression::Variable(name) = base else {
        return None;
    };
    let (format, index) = match index {
        ProgramExpression::Variable(name) => {
            let Some(LocalBinding::Object {
                value,
                program_type,
                volatile: false,
                ..
            }) = state.locals.binding(name)
            else {
                return None;
            };
            let native = value.native();
            let (format, index) = native.numeric_value().written_integer_operand()?;
            if MachineIntegerType::from_program_type(*program_type)? != format {
                return None;
            }
            (
                format,
                KernelTerm::written_machine_operand_view(format, index),
            )
        }
        ProgramExpression::Value(value) if !implicit => {
            let format = MachineIntegerType::from_program_type(value.program_type())?;
            (
                format,
                KernelTerm::written_machine_operand_view(format, value.machine_word(format)?),
            )
        }
        _ => return None,
    };
    let wide = match format {
        MachineIntegerType::Int32 => false,
        MachineIntegerType::UInt64 if !implicit => true,
        _ => return None,
    };
    if !implicit
        && !wide
        && let Some(LocalBinding::ArrayObject {
            program_type, slot, ..
        }) = state.locals.binding(name)
        && let Some((element_type, length)) = program_type.flat_array_parts()
        && program_expression_lvalue_type(state, target)? == element_type
    {
        let end = i32::try_from(length).ok()? as u32;

        let compare = |relation, operands| {
            StoredConditionTerm::word32_compare_views(MachineIntegerType::Int32, relation, operands)
        };
        let bounds = indexed_bound_propositions(
            compare(
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&super::operators::int32_literal(0)),
                    MachineOperandView::Shared(&index),
                ],
            ),
            compare(
                CompareRelation::LessThan,
                [
                    MachineOperandView::Shared(&index),
                    MachineOperandView::Shared(&super::operators::int32_literal(end)),
                ],
            ),
            implicit,
        );
        return Some(IndexedAccessPlan {
            bounds,
            storage: IndexedStorage::LocalArray(slot),
            index,
            element_type,
        });
    }
    let Some(LocalBinding::Object {
        value,
        program_type,
        volatile: false,
        pointee_volatile: false,
        ..
    }) = state.locals.binding(name)
    else {
        return None;
    };
    let element_type = program_type.pointee_type()?;
    if (implicit && element_type != ProgramType::Int32)
        || program_expression_lvalue_type(state, target)? != element_type
    {
        return None;
    }
    let base = value.pointer()?;
    let address = base.address();
    if address.base != AddressBase::ExternalArgument
        || address != &address.object_base()
        || base.provenance() != &address.object_identity()
        || base.bounds().is_some()
        || implicit
            && MachineOperandView::Shared(&index)
                .written_literal()
                .is_some()
    {
        return None;
    }
    let resources = state.resources();
    let range = match access {
        IndexedAccess::Read => resources.unique_memory_member_with_base(address, true)?,
        IndexedAccess::WrittenStore => resources.indexed_store_range(address)?,
        IndexedAccess::ImplicitStore => {
            let mut owners = resources.owned_memory_facts_in_block(&address.base);
            let range = owners.next()?.memory_own_range()?;
            if owners.next().is_some() || range.base() != address {
                return None;
            }
            range
        }
    };
    if range.has_wide_bounds() != wide
        || range.element_width() != element_type.byte_width()
        || implicit && range.start_operand().word32_constant() != Some(0)
    {
        return None;
    }
    let index_view = MachineOperandView::Shared(&index);
    let (lower, upper) = if wide {
        let (start, end) = range.wide_bound_operands()?;
        let compare = StoredConditionTerm::unsigned_word64_order_views;
        (
            compare(CompareRelation::LessEqual, start, index_view),
            compare(CompareRelation::LessThan, index_view, end),
        )
    } else {
        let compare = |relation, operands| {
            StoredConditionTerm::word32_compare_views(MachineIntegerType::Int32, relation, operands)
        };
        (
            compare(
                CompareRelation::LessEqual,
                [range.start_operand(), index_view],
            ),
            compare(CompareRelation::LessThan, [index_view, range.end_operand()]),
        )
    };
    Some(IndexedAccessPlan {
        bounds: indexed_bound_propositions(lower, upper, implicit),
        storage: IndexedStorage::HeldRange { base, range, wide },
        index,
        element_type,
    })
}

fn indexed_bound_propositions(
    lower: StoredConditionTerm,
    upper: StoredConditionTerm,
    implicit: bool,
) -> Option<[Proposition; 2]> {
    if !implicit
        && [lower.producer_view(), upper.producer_view()]
            .into_iter()
            .all(|bound| PureFactContext::decide_intrinsic_operand(bound) == Some(true))
    {
        return None;
    }
    Some([
        Proposition::condition_is(lower, true),
        Proposition::condition_is(upper, true),
    ])
}

/// Build a conditional operand's read of an unchanged entry cell. The
/// written range and its strict bounds supply authority for the same carrier.
/// The program point supplies the value independently of facts about the cell.
pub(super) fn prepare_indexed_scalar_read(
    state: &ExecutionState,
    expression: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<ExecutionValuePath>> {
    if !matches!(expression, ProgramExpression::Index(..)) {
        return Ok(None);
    }
    let Some(plan) = indexed_access_plan(state, expression, IndexedAccess::Read) else {
        return Ok(None);
    };
    let IndexedStorage::HeldRange { base, range, wide } = plan.storage else {
        return Ok(None);
    };
    let value_type = plan.element_type;
    let address = base.address().offset_by_typed_elements(
        MachineOperandView::Shared(&plan.index),
        value_type.byte_width(),
        wide,
        wide,
    );
    prepare_indexed_entry_value(
        state,
        base,
        range,
        address,
        value_type,
        plan.bounds
            .into_iter()
            .map(indexed_read_requirement)
            .collect(),
        assumptions,
        budget,
    )
}

/// Read one symbolically addressed cell at its recorded entry version.
#[allow(clippy::too_many_arguments)]
pub(super) fn prepare_indexed_entry_value(
    state: &ExecutionState,
    base: &Pointer,
    range: &MemoryRange,
    address: Address,
    value_type: ProgramType,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<ExecutionValuePath>> {
    if range.has_holes()
        || range.promises_no_value
        || base.access_provenance() != range.access_provenance()
    {
        return Ok(None);
    }
    let width = value_type.byte_width();
    let lvalue = LValue::memory_with_volatile(address.clone(), value_type, false)
        .with_bounds_of(base)
        .with_access_class(CAccessClass::of_kernel_type(value_type));
    if crate::kernel::functions::read_may_meet_unwritten_object(
        state.memory(),
        &address,
        width,
        false.into(),
        assumptions,
    ) || crate::kernel::functions::read_may_meet_unwritten_padding(
        state.memory(),
        &address,
        width,
        assumptions,
    ) || effective_type_refusal(state.memory(), &address, &lvalue).is_some()
    {
        return Ok(None);
    }
    let origin = state.program_point();
    let Some(version) =
        LoadKind::of_type(value_type).and_then(|kind| origin.entry_integer_version(&address, kind))
    else {
        return Ok(None);
    };
    budget.consume_expression_step()?;
    let mut path = super::memory_loads::evaluate_program_indexed_read(
        version,
        &origin,
        address,
        value_type,
        ExecutionFacts::new(),
        obligations,
    );
    if let ExpressionOutcome::Value(value) = &path.outcome {
        add_retained_local_range_facts(&mut path.facts, assumptions, value);
    }
    Ok(Some(path))
}

/// Reads an lvalue, filing the type range of each narrow integer value the
/// read produces.
///
/// A narrow value is in its type's range wherever one exists (see
/// [`crate::kernel::c_narrow_integer_range_facts`]), and a parameter's range
/// is an entry fact. Every other narrow value an expression can hold -- a
/// loaded cell, a local a loop or a call gave a fresh value -- enters it
/// through this read or as a substituted `ProgramExpression::Value`, so the range
/// is filed at those two points, once where the value is produced, and no
/// operator that later widens the value restates it. A range the context
/// already holds exactly is not refiled.
pub(in crate::kernel) fn read_retained_lvalue_paths(
    state: &ExecutionState,
    outcome: LValueOutcome,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    source: Option<&LoadSourceId>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    let mut paths = read_retained_lvalue_paths_without_ranges(
        state,
        outcome,
        facts,
        obligations,
        source,
        assumptions,
        budget,
    )?;
    for path in &mut paths {
        let ExpressionOutcome::Value(value) = &path.outcome else {
            continue;
        };
        add_retained_local_range_facts(&mut path.facts, assumptions, value);
    }
    Ok(paths)
}

pub(super) fn add_retained_local_range_facts(
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    value: &ExecutionValue,
) {
    add_bool_cast_range_facts(facts, assumptions, || {
        crate::kernel::retained_bool_cast_range_facts(value)
    });
}

/// A successful C access supplies the value. The call output receipt
/// gives the same read a proof name, including reads through a local binding.
fn record_call_output_read(
    state: &ExecutionState,
    lvalue: &LValue,
    pointer: &Address,
    outcome: &ExpressionOutcome<ExecutionValue>,
    facts: &mut ExecutionFacts,
) {
    if lvalue.is_volatile()
        || SpecificationAccessScope::is_active()
        || !ProgramPoint::supports_local_call_output(pointer)
    {
        return;
    }
    let ExpressionOutcome::Value(value) = outcome else {
        return;
    };
    let Some(format) = MachineIntegerType::from_program_type(lvalue.value_type) else {
        return;
    };
    let kind = LoadKind::of_type(lvalue.value_type).expect("integer call output");
    let Some(version) = state
        .program_point()
        .call_output_integer_version(pointer, kind)
    else {
        return;
    };
    let native;
    let (carrier, operand) = if let Some(integer) = value.written_machine() {
        integer
    } else {
        // Boolean bytes and pointer words use their underlying numeric value.
        native = value.native();
        let numeric = native.numeric_value();
        if !LoadKind::of_value(numeric).is_some_and(|value_kind| kind.reads_word_of(value_kind)) {
            return;
        }
        let Some(bits) = crate::kernel::spec::program_value_bitvector_input(numeric) else {
            return;
        };
        (format, bits)
    };
    if !LoadKind::of_type(carrier.program_type())
        .is_some_and(|value_kind| kind.reads_word_of(value_kind))
    {
        return;
    }
    let cell = select_exact_scalar_cell(&version, pointer, kind, kind.byte_width());
    let read = KernelTerm::from_owned_machine_read(format, cell.written_read(kind));
    let read = MachineOperandView::Shared(&read);
    if operand.read_kind().is_some() && operand.same_predicate_operand(read) {
        return;
    }
    let comparison = if format.bits() == 128 {
        let Some((_, [read, selected])) =
            super::operators::matching_wide_integer_operands((format, read), (carrier, operand))
        else {
            return;
        };
        crate::kernel::IntegerComparisonOperator::Equal.condition(read, selected)
    } else {
        StoredConditionTerm::machine_compare_views(format, CompareRelation::Equal, [read, operand])
    };
    facts.push(ExecutionPureFact {
        logical_read_equation: true,
        ..ExecutionPureFact::certified(Proposition::condition_is(comparison, true))
    });
}

fn read_retained_lvalue_paths_without_ranges(
    state: &ExecutionState,
    outcome: LValueOutcome,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    source: Option<&LoadSourceId>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExecutionValuePath>> {
    // A scalar declared without a value whose storage a callee's checked
    // postcondition states `defined` is read from that storage: the call
    // wrote it through its address, which the name's binding never sees.
    if let LValueOutcome::LValue(lvalue) = &outcome
        && let LValueStorage::Local { name } = &lvalue.storage
        && let Some(LocalBinding::UninitializedObject {
            program_type,
            slot,
            volatile,
            pointee_volatile,
            ..
        }) = state.locals.binding(name)
        && assumptions.has_memory_read_defined_evidence(
            state.memory(),
            &state.memory_point(),
            slot,
            *program_type,
        )
    {
        let memory = LValue::memory_with_qualifiers(
            slot.clone(),
            *program_type,
            *volatile,
            *pointee_volatile,
        );
        return read_retained_lvalue_paths_without_ranges(
            state,
            LValueOutcome::LValue(memory),
            facts,
            obligations,
            source,
            assumptions,
            budget,
        );
    }
    Ok(match outcome {
        LValueOutcome::LValue(lvalue) => match &lvalue.storage {
            LValueStorage::Local { name } => {
                let local_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                if let Some(pointer) = state.locals.slot(name)
                    && let Some(refusal) = subobject_access_refusal(
                        pointer,
                        &lvalue,
                        crate::kernel::AccessExtent::of_type(lvalue.value_type),
                        &facts,
                        &obligations,
                        &local_assumptions,
                    )
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(refusal),
                        facts,
                        obligations,
                    }]);
                }
                if let Some(pointer) = state.locals.slot(name)
                    && lvalue.provenance.as_ref().is_some_and(|origin| {
                        !local_assumptions.provenance_equal(origin, &pointer.object_identity())
                            || !lvalue.bounds_known() && lvalue.bounds_owner().is_some()
                    })
                    && !state.resources().permits_designated_memory_read(
                        pointer,
                        lvalue.access_provenance(),
                        lvalue.value_type.byte_width(),
                        &local_assumptions,
                    )
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(
                                MemoryRange::from_bound_operands(
                                    pointer.clone(),
                                    0u32.into(),
                                    1u32.into(),
                                    lvalue.value_type.byte_width(),
                                    crate::kernel::RangeIndexKind::Int32,
                                ),
                            )),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                if matches!(
                    state.locals.binding(name),
                    Some(
                        LocalBinding::Object {
                            storage_declared: true,
                            ..
                        } | LocalBinding::UninitializedObject { .. }
                    )
                ) && let Some(pointer) = state.locals.slot(name)
                    && state.memory().requires_explicit_scalar_ownership(pointer)
                    && !assumptions.should_allow_symbolic_contract_loads()
                    && !local_read_permitted(state, pointer, lvalue.value_type, assumptions)
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(MemoryRange::access(
                                pointer.clone(),
                                lvalue.value_type,
                            ))),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                let outcome = match state.locals.get(name) {
                    Some(value) if retained_value_accepted(lvalue.value_type, value) => {
                        let value = if value.shared().is_some()
                            && !value.program_type().is_thin_pointer()
                        {
                            value.clone().into_value()
                        } else if let Some(pointer) = value.pointer() {
                            value.retain_checked_pointer(ProgramValue::Pointer(pointer.clone()))
                        } else {
                            let native = value.native();
                            let native = native.into_owned();
                            if native.program_type().is_thin_pointer() {
                                value.retain_checked_pointer(native)
                            } else {
                                native.into()
                            }
                        };
                        ExpressionOutcome::Value(value)
                    }
                    Some(_) => ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch),
                    None if matches!(
                        state.locals.binding(name),
                        Some(LocalBinding::UninitializedObject { .. })
                    ) =>
                    {
                        ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::UninitializedRead)
                    }
                    None => ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        name.to_string(),
                    )),
                };
                let mut facts = facts;
                if let Some(pointer) = state.locals.slot(name) {
                    record_call_output_read(state, &lvalue, pointer, &outcome, &mut facts);
                }
                if lvalue.is_volatile()
                    && !SpecificationAccessScope::is_active()
                    && let ExpressionOutcome::Value(value) = &outcome
                    && let Some(pointer) = lvalue.pointer(state)
                {
                    facts.push(volatile_access_fact(
                        budget,
                        VolatileAccessKind::Read,
                        pointer,
                        lvalue.value_type,
                        value.clone(),
                    )?);
                }
                let mut path = ExecutionValuePath {
                    outcome,
                    facts,
                    obligations,
                };
                // A byte write through the local's address may leave any byte.
                // Only `_Bool` stores reach a local whose address is not taken.
                if lvalue.value_type == ProgramType::Bool
                    && !SpecificationAccessScope::is_active()
                    && let Some(pointer) = state.locals.slot(name)
                    && crate::kernel::primitives::local_byte_can_be_written(pointer)
                {
                    let point = state.program_point();
                    super::memory_loads::owe_local_boolean_byte(
                        &point,
                        pointer,
                        &mut path,
                        assumptions,
                    );
                }
                vec![path]
            }
            LValueStorage::Memory { pointer } => {
                if state.memory().is_in_reallocating_block(pointer) {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(
                            RuntimeError::UnresolvedAllocationOutcome,
                        ),
                        facts,
                        obligations,
                    }]);
                }
                if state.memory().is_ended_local_address(pointer) {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::InvalidMemory,
                        ),
                        facts,
                        obligations,
                    }]);
                }
                if state
                    .memory()
                    .is_deallocated_heap_address(pointer, assumptions)
                {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(
                            UndefinedBehavior::InvalidMemory,
                        ),
                        facts,
                        obligations,
                    }]);
                }
                let effective_assumptions =
                    assumptions_with_path_context(assumptions, &facts, &obligations);
                if let Some(refusal) = subobject_access_refusal(
                    pointer,
                    &lvalue,
                    crate::kernel::AccessExtent::of_type(lvalue.value_type),
                    &facts,
                    &obligations,
                    &effective_assumptions,
                )
                .or_else(|| {
                    (!SpecificationAccessScope::is_active())
                        .then(|| effective_type_refusal(state.memory(), pointer, &lvalue))
                        .flatten()
                }) {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::UndefinedBehavior(refusal),
                        facts,
                        obligations,
                    }]);
                }
                let is_external = is_external_memory_pointer(pointer)
                    || state.memory().requires_explicit_read_authority(pointer)
                    || lvalue.provenance.as_ref().is_some_and(|origin| {
                        !effective_assumptions.provenance_equal(origin, &pointer.object_identity())
                            || !lvalue.bounds_known() && lvalue.bounds_owner().is_some()
                    });
                let require_owned = assumptions.should_require_owned_expression_loads();
                // An aggregate a call returns by value is a fresh object the
                // abstract machine creates for its caller alone, which no
                // resource can name; a contract reads its fields, as
                // `nodes(result.head)` does, before the caller copies it out.
                let returned_aggregate = SpecificationAccessScope::is_active()
                    && matches!(pointer.base, AddressBase::Temporary(_));
                // A value of an abstract type is read whole: its object.
                let abstract_object = matches!(lvalue.value_type,
                    ProgramType::Parameter(parameter) if parameter.has_abstract_size());
                let read_authority: ReadAuthority = if !(is_external || require_owned) {
                    // This function's own storage needs no permission, but only
                    // its clause can say an object without a size is written.
                    if abstract_object {
                        let object = MemoryRange::access(pointer.clone(), lvalue.value_type);
                        state
                            .resources()
                            .object_read(&object, &effective_assumptions)
                            .without_permission()
                    } else {
                        false.into()
                    }
                } else if returned_aggregate {
                    true.into()
                } else if !require_owned && assumptions.should_allow_symbolic_contract_loads() {
                    ReadAuthority::contract_text()
                } else {
                    crate::kernel::api::with_extended_dag_bridging(|| {
                        if abstract_object {
                            state.resources().object_read(
                                &MemoryRange::access(pointer.clone(), lvalue.value_type),
                                &effective_assumptions,
                            )
                        } else {
                            let mut authority = state.resources().designated_memory_read(
                                pointer,
                                lvalue.access_provenance(),
                                lvalue.value_type.byte_width(),
                                &effective_assumptions,
                            );
                            authority.is_contract_text = SpecificationAccessScope::is_active();
                            authority
                        }
                    })
                };
                let has_read_resource = read_authority.held;
                if (is_external || require_owned) && !has_read_resource && abstract_object {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(MemoryRange::access(
                                pointer.clone(),
                                lvalue.value_type,
                            ))),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                if (is_external || require_owned) && !has_read_resource {
                    return Ok(vec![ExecutionValuePath {
                        outcome: ExpressionOutcome::RuntimeError(RuntimeError::MissingResource {
                            resource: Box::new(ResourceFact::view_memory(
                                MemoryRange::new_with_element_width(
                                    pointer.clone(),
                                    &crate::kernel::KernelTerm::int32_literal(0),
                                    &crate::kernel::KernelTerm::int32_literal(1),
                                    lvalue.value_type.byte_width(),
                                ),
                            )),
                        }),
                        facts,
                        obligations,
                    }]);
                }
                let bit_field_mask = match lvalue.access_class() {
                    Some(CAccessClass::BitFieldByte(mask)) => Some(mask.get()),
                    _ => None,
                };
                if let Some(mask) = bit_field_mask {
                    let resolved =
                        resolve_local_pointer_alias(state, pointer, &effective_assumptions);
                    if !resolved.base.is_local_block()
                        || !state.memory().access_in_bounds(&resolved, 1)
                    {
                        return Ok(vec![ExecutionValuePath {
                            outcome: ExpressionOutcome::UndefinedBehavior(
                                UndefinedBehavior::InvalidMemory,
                            ),
                            facts,
                            obligations,
                        }]);
                    }
                    if let Some(byte) = state.memory().heap.initialized.partial_byte(&resolved) {
                        let outcome = if byte.mask & mask != mask {
                            ExpressionOutcome::UndefinedBehavior(
                                UndefinedBehavior::UninitializedRead,
                            )
                        } else if let Some(ProgramValue::UInt8(value)) = &byte.value {
                            ExpressionOutcome::Value(
                                ProgramValue::UInt8(super::byte_view::mask_byte(
                                    value.clone(),
                                    mask,
                                ))
                                .into(),
                            )
                        } else {
                            ExpressionOutcome::RuntimeError(RuntimeError::FunctionContract(
                                "bit-field read requires a retained value for the selected bits"
                                    .into(),
                            ))
                        };
                        return Ok(vec![ExecutionValuePath {
                            outcome,
                            facts,
                            obligations,
                        }]);
                    }
                }
                let can_name_read = !lvalue.is_volatile() || SpecificationAccessScope::is_active();
                let uses_entry_version = has_read_resource
                    && (lvalue.value_type.is_thin_pointer()
                        || matches!(
                            lvalue.value_type,
                            ProgramType::Int8
                                | ProgramType::UInt8
                                | ProgramType::Int16
                                | ProgramType::UInt16
                                | ProgramType::Int32
                                | ProgramType::UInt32
                                | ProgramType::Int64
                                | ProgramType::UInt64
                                | ProgramType::Int128
                                | ProgramType::UInt128
                                | ProgramType::Parameter(_)
                        ))
                    && pointer.base == AddressBase::ExternalArgument
                    && can_name_read;
                let is_integer =
                    crate::kernel::MachineIntegerType::from_program_type(lvalue.value_type)
                        .is_some();
                let may_use_loaded_entry_version = has_read_resource
                    && can_name_read
                    && matches!(pointer.base, AddressBase::Load(_))
                    && is_integer;
                let may_use_recorded_integer_version = can_name_read
                    && ((is_integer && ProgramPoint::supports_local_call_output(pointer))
                        || ProgramPoint::supports_static_entry_version(pointer, lvalue.value_type));
                let point = state.program_point();
                let uses_recorded_point = uses_entry_version
                    || may_use_loaded_entry_version
                    || may_use_recorded_integer_version
                    || (can_name_read
                        && (lvalue.value_type == ProgramType::Bool
                            || crate::kernel::KernelFloatType::from_program_type(
                                lvalue.value_type,
                            )
                            .is_some()));
                let entry_read = uses_recorded_point.then_some(&point).and_then(|point| {
                    let entry = match lvalue.value_type {
                        ProgramType::Int8
                        | ProgramType::UInt8
                        | ProgramType::Int16
                        | ProgramType::UInt16
                        | ProgramType::Int32
                        | ProgramType::Int64
                        | ProgramType::UInt64
                        | ProgramType::Int128
                        | ProgramType::UInt128 => point
                            .entry_integer_version(pointer, LoadKind::of_type(lvalue.value_type)?),
                        ProgramType::Parameter(parameter) => {
                            point.generic_entry_version(pointer, parameter)
                        }
                        _ => None,
                    }?;
                    Some((entry, point))
                });
                let mut obligations = obligations;
                let mut paths = if let Some((entry, point)) = entry_read {
                    // Bytes nothing changed since entry may never have been
                    // written: the entry did not know of a body opened since.
                    if !SpecificationAccessScope::is_active() {
                        super::memory_loads::owe_entry_cell_read(
                            state,
                            pointer,
                            lvalue.value_type,
                            read_authority,
                            &effective_assumptions,
                            &mut obligations,
                        );
                    }
                    let evaluate = if SpecificationAccessScope::is_active() {
                        super::memory_loads::evaluate_retained_indexed_read
                    } else {
                        super::memory_loads::evaluate_program_indexed_read
                    };
                    vec![evaluate(
                        entry,
                        point,
                        pointer.clone(),
                        lvalue.value_type,
                        facts,
                        obligations,
                    )]
                } else {
                    evaluate_retained_memory_load_paths(
                        &point,
                        pointer.clone(),
                        lvalue.value_type,
                        facts,
                        obligations,
                        assumptions,
                        if is_external {
                            read_authority
                        } else {
                            false.into()
                        },
                        lvalue.is_volatile() && !SpecificationAccessScope::is_active(),
                        source,
                        budget.program_byte_order(),
                        uses_recorded_point,
                    )
                };
                for path in &mut paths {
                    record_call_output_read(
                        state,
                        &lvalue,
                        pointer,
                        &path.outcome,
                        &mut path.facts,
                    );
                }
                if lvalue.value_type == ProgramType::Bool && !SpecificationAccessScope::is_active()
                {
                    super::memory_loads::owe_boolean_byte(&point, pointer, &mut paths, assumptions);
                }
                if let Some(mask) = bit_field_mask {
                    for path in &mut paths {
                        if let ExpressionOutcome::Value(value) = &mut path.outcome
                            && let ProgramValue::UInt8(bits) = value.native().as_ref()
                        {
                            *value = ProgramValue::UInt8(super::byte_view::mask_byte(
                                bits.clone(),
                                mask,
                            ))
                            .into();
                        }
                    }
                }
                // A pointer read from memory designates an object of the
                // class its lvalue's type points to, unless it carries the
                // class of the declaration that formed it.
                if let Some(pointee) = lvalue.access_class().and_then(|class| class.pointee()) {
                    for path in &mut paths {
                        if let ExpressionOutcome::Value(value) = &mut path.outcome
                            && value.pointer().is_some()
                        {
                            *value = value.retain_checked_pointer(
                                value
                                    .native()
                                    .into_owned()
                                    .with_pointer_declared_object_class(Some(pointee.clone())),
                            );
                        }
                    }
                }
                if let Some(source) = source.and_then(|source| source.reference_access.as_ref())
                    && source.kind == crate::kernel::ReferenceAccessKind::Read
                {
                    let at = state.observation_point_id();
                    for path in &mut paths {
                        if matches!(path.outcome, ExpressionOutcome::Value(_)) {
                            let mut fact =
                                ExecutionPureFact::certified(Proposition::MemoryReadDefined {
                                    point: state.memory_point(),
                                    at,
                                    memory: state.memory().clone(),
                                    pointer: pointer.clone(),
                                    value_type: lvalue.value_type,
                                });
                            fact.public = false;
                            // This is a consequence of completing the read,
                            // never a condition selecting an evaluation path.
                            fact.logical_read_equation = true;
                            fact.reference_observation =
                                crate::kernel::source_access::ReferenceObservationSource::new(
                                    source.clone(),
                                    pointer.clone(),
                                    state.memory(),
                                    at,
                                    lvalue.value_type,
                                );
                            path.facts.push(fact);
                        }
                    }
                }
                if !lvalue.is_volatile() || SpecificationAccessScope::is_active() {
                    return Ok(paths
                        .into_iter()
                        .map(|path| {
                            path.map_value(|value| match value {
                                ExecutionValue::Native(value) => {
                                    ExecutionValue::retain_formed_pointer(value)
                                }
                                value => value,
                            })
                        })
                        .collect());
                }
                for path in &mut paths {
                    if let ExpressionOutcome::Value(value) = &path.outcome {
                        path.facts.push(volatile_access_fact(
                            budget,
                            VolatileAccessKind::Read,
                            pointer.clone(),
                            lvalue.value_type,
                            value.clone(),
                        )?);
                    }
                }
                paths
                    .into_iter()
                    .map(|path| {
                        path.map_value(|value| match value {
                            ExecutionValue::Native(value) => {
                                ExecutionValue::retain_formed_pointer(value)
                            }
                            value => value,
                        })
                    })
                    .collect()
            }
        },
        LValueOutcome::UndefinedBehavior(undefined_behavior) => vec![ExecutionValuePath {
            outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
            facts,
            obligations,
        }],
        LValueOutcome::RuntimeError(error) => vec![ExecutionValuePath {
            outcome: ExpressionOutcome::RuntimeError(error),
            facts,
            obligations,
        }],
    })
}

/// The address `&name` evaluates to in `state`, for a local or parameter
/// object `state` binds: the place a recorded point holds, which a
/// specification read `at(point, &name)` names after the object has left
/// scope. `None` unless the evaluation is one path to a pointer with no
/// obligation.
pub fn recorded_local_address(state: &ExecutionState, name: &BindingName) -> Option<ProgramValue> {
    if !state.locals().binds(name.clone()) {
        return None;
    }
    let paths = address_of_lvalue_paths(
        state,
        &ProgramExpression::Variable(name.clone()),
        &PureFactContext::new(),
        &mut ExecutionBudget::for_new_execution(),
    )
    .ok()?;
    let [path] = paths.as_slice() else {
        return None;
    };
    match &path.outcome {
        ExpressionOutcome::Value(value @ ProgramValue::Pointer(_))
            if path.obligations.is_empty() =>
        {
            Some(value.clone())
        }
        _ => None,
    }
}

pub(in crate::kernel) fn address_of_lvalue_paths(
    state: &ExecutionState,
    target: &ProgramExpression,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<ExpressionPath>> {
    let mut paths = Vec::new();
    for lvalue_path in evaluate_program_lvalue_paths(state, target, assumptions, budget)? {
        paths.push(match lvalue_path.outcome {
            LValueOutcome::LValue(lvalue) => match lvalue.pointer(state) {
                Some(pointer) => {
                    let pointer_type = lvalue.value_type().ptr();
                    let facts = lvalue_path.facts;
                    let mut address =
                        Pointer::new(pointer, pointer_type).with_bounds(lvalue.bounds().cloned());
                    if lvalue.bounds_known() && lvalue.bounds().is_none() {
                        address = address.with_root_bounds();
                    }
                    if let Some(provenance) = &lvalue.provenance {
                        address = address
                            .with_provenance(provenance.clone())
                            .with_bounds_owner(lvalue.bounds_owner().cloned());
                    }
                    let value = ProgramValue::Pointer(address);
                    ExpressionPath {
                        outcome: ExpressionOutcome::Value(value),
                        facts,
                        obligations: lvalue_path.obligations,
                    }
                }
                None => ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(RuntimeError::UnboundVariable(
                        format!("{target:?}"),
                    )),
                    facts: lvalue_path.facts,
                    obligations: lvalue_path.obligations,
                },
            },
            LValueOutcome::UndefinedBehavior(undefined_behavior) => ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(undefined_behavior),
                facts: lvalue_path.facts,
                obligations: lvalue_path.obligations,
            },
            LValueOutcome::RuntimeError(error) => ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(error),
                facts: lvalue_path.facts,
                obligations: lvalue_path.obligations,
            },
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

pub(in crate::kernel) fn is_external_memory_pointer(pointer: &Address) -> bool {
    !pointer.base.is_local_block()
        && !pointer.base.is_global_block()
        && !pointer.base.is_static_block()
        && !pointer.base.starts_with("string:")
        && !pointer.base.is_havoc_block()
}

pub(in crate::kernel) fn resolve_local_pointer_alias(
    state: &ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Address {
    state
        .locals
        .slots()
        .find(|slot| {
            **slot == *pointer
                || pointers_proven_equal_for_memory_resolution(pointer, slot, assumptions)
        })
        .cloned()
        .or_else(|| resolve_outer_local_alias(state, pointer, assumptions))
        .unwrap_or_else(|| pointer.clone())
}

/// The address, in a live local object, that `pointer` is known to equal.
/// An inlined body's frame does not list its callers' locals, so they are
/// found through the equality graph's index of the pointer's class. Without
/// this a store through such a pointer would leave the local without a cell,
/// and the caller could not see a later store to it.
fn resolve_outer_local_alias(
    state: &ExecutionState,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> Option<Address> {
    if pointer.base.is_local_block() {
        return None;
    }
    let graph = &assumptions.equality_graph;
    graph
        .local_slot_alias_blocks(pointer)
        .into_iter()
        .map(|block| Address::new(block, AddressOffset::constant(0)))
        .filter(|object| {
            state.memory().has_block(&object.base) && !state.memory().is_ended_local_address(object)
        })
        .find_map(|object| graph.pointer_at_base(pointer, &object))
}

pub(in crate::kernel) fn program_expression_pointee_type(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<ProgramType> {
    match expression {
        ProgramExpression::Value(value) => value.program_type().pointee_type(),
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => program_expression_field_type(state, value, variant, *index)?.pointee_type(),
        ProgramExpression::Variable(name) => match state.locals.binding(name) {
            Some(LocalBinding::Object { program_type, .. }) => program_type.pointee_type(),
            Some(LocalBinding::UninitializedObject { program_type, .. }) => {
                program_type.pointee_type()
            }
            Some(LocalBinding::GlobalObject { program_type, .. }) => program_type.pointee_type(),
            Some(LocalBinding::ArrayObject { program_type, .. }) => {
                program_type.array_element_type()
            }
            Some(LocalBinding::AggregateObject { layout, .. }) => layout.address_type().pointee(),
            None => {
                let ty = name.static_id()?.metadata()?.program_type;
                ty.subscript_type()
                    .or_else(|| ty.is_aggregate().then_some(ty))
            }
        },
        ProgramExpression::StringLiteral(identity) => state
            .literal_values
            .get(identity)?
            .program_type()
            .pointee_type(),
        ProgramExpression::StepResult { step, .. } => {
            state.step_result(*step)?.program_type().pointee_type()
        }
        ProgramExpression::Cast { target_type, .. } => target_type.pointee_type(),
        ProgramExpression::AddressOf(target)
        | ProgramExpression::CheckedObjectAddress(_, target) => {
            program_expression_lvalue_type(state, target)
        }
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. } => {
            program_expression_pointee_type(state, pointer)
        }
        ProgramExpression::TypedLoad { value_type, .. } => value_type.subscript_type(),
        ProgramExpression::Add(left, right) => program_expression_pointee_type(state, left)
            .or_else(|| program_expression_pointee_type(state, right)),
        ProgramExpression::Subtract(left, _) => program_expression_pointee_type(state, left),
        // An indexed pointer expression is itself the value stored in the
        // selected cell. For `slots[0]` where `slots` is `int32**`, the
        // lvalue type is `int32*`, so its pointee type is `int32`.
        ProgramExpression::Load(base) | ProgramExpression::Index(base, _) => {
            program_expression_pointee_type(state, base).and_then(ProgramType::pointee_type)
        }
        // A slice's data pointer points at its elements, so `s.as_ptr() + k`
        // steps by an element.
        ProgramExpression::SliceData(slice) => match slice.as_ref() {
            ProgramExpression::SliceFromRawParts { data, .. } => {
                program_expression_pointee_type(state, data)
            }
            slice => program_expression_slice_element(state, slice),
        },
        _ => None,
    }
}

/// The element type of the slice `expression` names, from its declared type:
/// a slice local or object read, a slice value, a call's slice result, or a
/// cast to a slice type. `None` for an expression with no declared slice type.
fn program_expression_slice_element(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<crate::kernel::ProgramType> {
    let slice_type = match expression {
        ProgramExpression::Value(value) => value.program_type(),
        ProgramExpression::StepResult { step, .. } => state.step_result(*step)?.program_type(),
        ProgramExpression::Cast { target_type, .. } => *target_type,
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => program_expression_field_type(state, value, variant, *index)?,
        expression => program_expression_lvalue_type(state, expression)?,
    };
    slice_type.slice_element()
}

/// The declared program type of field `index` of `variant` of the value
/// `value` names, a local or a field of one: the type a tuple's `pair.0`
/// has. `None` for a value whose type is not declared or a field that is
/// not a program value.
fn program_expression_field_type(
    state: &ExecutionState,
    value: &ProgramExpression,
    variant: &str,
    index: usize,
) -> Option<ProgramType> {
    let value_type = match value {
        ProgramExpression::Value(value) => value.program_type(),
        ProgramExpression::StepResult { step, .. } => state.step_result(*step)?.program_type(),
        ProgramExpression::EnumConstruct { enum_type, .. } => ProgramType::Parameter(*enum_type),
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => program_expression_field_type(state, value, variant, *index)?,
        value => program_expression_lvalue_type(state, value)?,
    };
    let ProgramType::Parameter(name) = value_type else {
        return None;
    };
    name.algebraic_type().program_field_type(variant, index)
}

pub(in crate::kernel) fn program_expression_lvalue_type(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<ProgramType> {
    match expression {
        ProgramExpression::Variable(name) => state
            .locals
            .object_type(name)
            .or_else(|| Some(name.static_id()?.metadata()?.program_type)),
        ProgramExpression::Load(pointer) => program_expression_pointee_type(state, pointer),
        ProgramExpression::TypedLoad { value_type, .. } => Some(*value_type),
        ProgramExpression::Index(base, _) => program_expression_pointee_type(state, base),
        _ => None,
    }
}

pub(in crate::kernel) fn program_expression_pointer_step_width(
    state: &ExecutionState,
    expression: &ProgramExpression,
) -> Option<u32> {
    program_expression_pointee_type(state, expression)?
        .checked_byte_width()
        .filter(|width| *width != 0)
}

/// The C `int` a condition evaluates to: `1` when it holds, `0` when it does
/// not, one path per outcome the facts leave open.
pub(in crate::kernel) fn condition_as_program_int32_paths(
    condition: impl Into<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    condition_as_program_int32_paths_valued(condition, facts, obligations, assumptions, false)
}

/// [`condition_as_program_int32_paths`] for the condition's negation: `0` when it
/// holds, `1` when it does not.
pub(in crate::kernel) fn condition_as_program_int32_not_paths(
    condition: impl Into<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    condition_as_program_int32_paths_valued(condition, facts, obligations, assumptions, true)
}

pub(in crate::kernel) fn condition_as_program_int32_paths_valued(
    condition: impl Into<StoredConditionTerm>,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    negated: bool,
) -> Vec<ExpressionPath> {
    stored_condition_as_program_int32_paths(
        condition.into(),
        facts,
        obligations,
        assumptions,
        negated,
    )
}

fn decide_program_guard(
    assumptions: &PureFactContext,
    facts: &ExecutionFacts,
    condition: &StoredConditionTerm,
) -> Option<bool> {
    let view = condition.producer_view();
    if view.overflow().is_some() {
        crate::kernel::reasoning::decide_stored_with_facts(assumptions, facts, condition)
    } else if let Some(native) = condition.is_pointer_equality().then_some(condition) {
        decide_with_facts(assumptions, facts, native)
    } else {
        assumptions.decide_boolean_operand(view).or_else(|| {
            if facts.is_empty() {
                return None;
            }
            let context = facts.iter().fold(assumptions.clone(), |context, fact| {
                context.assume_proposition(fact.proposition().clone())
            });
            context.decide_boolean_operand(view)
        })
    }
}

pub(in crate::kernel) fn stored_condition_as_program_int32_paths(
    condition: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    negated: bool,
) -> Vec<ExpressionPath> {
    let value = |holds: bool| int32(u32::from(holds != negated));
    let reading = if ConditionValueScope::is_active() {
        None
    } else {
        checked_max_minus_comparison(assumptions, condition.producer_view())
    };
    let decision = decide_program_guard(assumptions, &facts, &condition).or_else(|| {
        let reading = reading.as_ref()?;
        [true, false].into_iter().find(|truth| {
            let goal = Proposition::condition_is(reading.clone(), *truth);
            crate::kernel::proof::fact_reasoning::order_claim_forms(&goal)
                .iter()
                .any(|form| assumptions.proves_exact(form))
        })
    });
    match decision {
        Some(holds) => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value(holds)),
            facts,
            obligations,
        }],
        // A Rust `Bool` value (decision D5) is the condition, as its cast.
        None if ConditionValueScope::is_active() => vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(
                ExecutionValue::Shared(KernelTerm::boolean_cast(
                    MachineIntegerType::Int32,
                    if negated {
                        condition.negated()
                    } else {
                        condition
                    }
                    .kernel_operand(),
                ))
                .into_native(),
            ),
            facts,
            obligations,
        }],
        None => {
            let condition = reading.unwrap_or(condition);
            // `add_path_fact` refuses an outcome only when its opposite is
            // proved, from the operands' types alone or from the held facts.
            // That outcome is not reachable.
            [true, false]
                .into_iter()
                .filter_map(|holds| {
                    let mut facts = facts.clone();
                    add_path_fact(
                        &mut facts,
                        assumptions,
                        Proposition::condition_is(condition.clone(), holds),
                    )?;
                    Some(ExpressionPath {
                        outcome: ExpressionOutcome::Value(value(holds)),
                        facts,
                        obligations: obligations.clone(),
                    })
                })
                .collect()
        }
    }
}

/// The signed comparison against MAX - n can use the exact Integer
/// difference once n is nonnegative. Check that one sign by its indexed
/// comparison and leave the executed operands and returned term intact.
fn checked_max_minus_comparison(
    assumptions: &PureFactContext,
    condition: crate::kernel::BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    use crate::kernel::machine_integer::comparison::{
        condition_for_operand_views, structural_boolean_comparison_view,
    };
    use crate::kernel::{CompareRelation as R, MachineOperandView as View};
    let view = structural_boolean_comparison_view(condition)?;
    let (maximum, zero) = match view.format {
        MachineIntegerType::Int32 => (i64::from(i32::MAX), super::operators::int32_literal(0)),
        MachineIntegerType::Int64 => (i64::MAX, super::operators::int64_literal(0)),
        _ => return None,
    };
    if view.negated {
        return None;
    }
    let read = |operand: View<'_>| {
        let (format, MachineBinaryOp::Subtract, [base, subtracted]) = operand.binary()? else {
            return None;
        };
        if format != view.format
            || base.written_literal()?.constant_at(format)?.to_integer() != maximum.into()
            || subtracted.variable().is_none()
        {
            return None;
        }
        let nonnegative =
            condition_for_operand_views(format, R::GreaterEqual, [subtracted, View::Shared(&zero)]);
        if assumptions.known_stored_condition_value(&nonnegative) != Some(true)
            && !assumptions.proves_exact(&Proposition::condition_is(nonnegative, true))
        {
            return None;
        }
        Some(IntegerTerm::subtract(
            IntegerTerm::constant_i64(maximum),
            subtracted.observe(format)?,
        ))
    };
    let [left, right] = view
        .operands
        .each_ref()
        .map(|operand| operand.operand_view());
    let (left_read, right_read) = (read(left), read(right));
    if left_read.is_none() && right_read.is_none() {
        return None;
    }
    let left = left_read.or_else(|| left.observe(view.format))?;
    let right = right_read.or_else(|| right.observe(view.format))?;
    match view.relation {
        R::LessThan => {
            Some(crate::kernel::IntegerComparisonOperator::LessThan.condition(left, right))
        }
        R::LessEqual => {
            Some(crate::kernel::IntegerComparisonOperator::LessEqual.condition(left, right))
        }
        R::GreaterThan => {
            Some(crate::kernel::IntegerComparisonOperator::GreaterThan.condition(left, right))
        }
        R::GreaterEqual => {
            Some(crate::kernel::IntegerComparisonOperator::GreaterEqual.condition(left, right))
        }
        _ => None,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct TruthinessPath {
    pub(in crate::kernel) is_true: bool,
    pub(in crate::kernel) facts: ExecutionFacts,
    pub(in crate::kernel) obligations: Vec<ProofObligation>,
}

pub(in crate::kernel) fn retained_program_truthiness_paths(
    value: ExecutionValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    if let Some(is_zero) = retained_word_match_zero_test(&value) {
        return truthiness_from_zero(is_zero, facts, obligations, assumptions);
    }
    if !value.is_pointer_integer()
        && let Some((MachineIntegerType::Int64, root)) = value.machine()
        && matches!(root.node(), KernelTermNode::MemoryLoad { .. })
    {
        let zero = KernelTerm::machine_word(MachineIntegerType::Int64, 0);
        let is_zero = StoredConditionTerm::machine_compare_views(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [root, &zero].map(MachineOperandView::Shared),
        );
        return truthiness_from_zero(is_zero, facts, obligations, assumptions);
    }
    program_truthiness_paths(value.into_native(), facts, obligations, assumptions)
}

pub(super) fn retained_program_nonzero_test(value: &ExecutionValue) -> Option<StoredConditionTerm> {
    if let Some(is_zero) = retained_word_match_zero_test(value) {
        return Some(is_zero.negated());
    }
    StoredConditionTerm::nonzero_test(&value.clone().into_native())
}

fn retained_word_match_zero_test(value: &ExecutionValue) -> Option<StoredConditionTerm> {
    use MachineIntegerType as T;
    let (carrier, root) = value.machine()?;
    if !matches!(root.node(), KernelTermNode::Match(_)) {
        return None;
    }
    let (format, zero) = match carrier {
        // The 32-bit truth test uses the signed word equality with zero.
        T::Int32 | T::UInt32 => (T::Int32, super::operators::int32_literal(0)),
        // The 64-bit equality constructor shares one predicate between
        // signednesses and retains the operands at their own format.
        T::Int64 => (carrier, super::operators::int64_literal(0)),
        T::UInt64 => (carrier, super::operators::uint64_literal(0)),
        _ => return None,
    };
    Some(StoredConditionTerm::machine_compare_views(
        format,
        CompareRelation::Equal,
        [root, &zero].map(MachineOperandView::Shared),
    ))
}

pub(in crate::kernel) fn program_truthiness_paths(
    value: ProgramValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    match value.numeric_value().clone() {
        ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
        ProgramValue::Parameter(_) => {
            unreachable!("abstract truthiness must be rejected by the caller")
        }
        ProgramValue::Void => unreachable!("void truthiness must be rejected by the caller"),
        // A `Bool` (Stage 5) is tested by its own condition, read through
        // its negations, so `if (b)` for `b = x` splits on `x == 0`.
        ProgramValue::Bool(bits) => {
            let truth = bits.truth();
            let (condition, holds) =
                crate::kernel::BooleanOperandView::Shared(&truth).truth_test(true);
            truthiness_from_condition(condition, holds, facts, obligations, assumptions)
        }
        // An 8- or 16-bit integer is tested at its own format, as in
        // `StoredConditionTerm`'s truth of a program value.
        value @ (ProgramValue::Int8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::UInt16(_)) => {
            let (format, word) = value.written_integer_operand().expect("integer truthiness");
            let zero = KernelTerm::machine_word(format, 0);
            let is_zero = StoredConditionTerm::machine_compare_views(
                format,
                CompareRelation::Equal,
                [word, MachineOperandView::Shared(&zero)],
            );
            truthiness_from_zero(is_zero, facts, obligations, assumptions)
        }
        value @ (ProgramValue::Int32(_) | ProgramValue::UInt32(_)) => {
            let (_, word) = value.written_integer_operand().expect("integer truthiness");
            let is_zero = StoredConditionTerm::int32_is_zero(word);
            truthiness_from_zero(is_zero, facts, obligations, assumptions)
        }
        ProgramValue::Int64(bits) => {
            let format = MachineIntegerType::Int64;
            let zero = KernelTerm::machine_word(format, 0);
            let is_zero = StoredConditionTerm::machine_compare_views(
                format,
                CompareRelation::Equal,
                [bits.operand_root(), &zero].map(MachineOperandView::Shared),
            );
            truthiness_from_zero(is_zero, facts, obligations, assumptions)
        }
        ProgramValue::UInt64(bits) => {
            let is_zero = StoredConditionTerm::pointer_word_is_zero(MachineOperandView::Shared(
                bits.operand_root(),
            ));
            truthiness_from_zero(is_zero, facts, obligations, assumptions)
        }
        value @ (ProgramValue::Int128(_) | ProgramValue::UInt128(_)) => {
            let (ty, operand) = value.written_integer_operand().expect("wide integer");
            let integer = operand.observe(ty).expect("typed wide integer");
            let is_zero = crate::kernel::IntegerComparisonOperator::Equal
                .condition(integer, IntegerTerm::constant(0.into()));
            truthiness_from_zero(is_zero, facts, obligations, assumptions)
        }
        ProgramValue::Float32(bits) => truthiness_from_zero(
            StoredConditionTerm::from_root(
                crate::kernel::FloatOperandView::Shared(bits.root()).program_zero_test(),
            )
            .expect("float zero test"),
            facts,
            obligations,
            assumptions,
        ),
        ProgramValue::Float64(bits) => truthiness_from_zero(
            StoredConditionTerm::from_root(
                crate::kernel::FloatOperandView::Shared(bits.root()).program_zero_test(),
            )
            .expect("float zero test"),
            facts,
            obligations,
            assumptions,
        ),
        ProgramValue::Pointer(pointer) => {
            // A condition path refuses a slice before it is tested
            // (`refuse_wide_pointer_conditions`).
            assert!(
                !pointer.is_wide(),
                "internal error: a truth test of a slice is refused before it is tested"
            );
            let is_null = pointer_is_null_condition(pointer.address().clone());
            truthiness_from_zero_test(
                is_null,
                facts,
                obligations,
                assumptions,
                "unknown pointer truthiness fact should be consistent",
            )
        }
    }
}

pub(super) fn truthiness_from_condition(
    condition: StoredConditionTerm,
    holds: bool,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    match decide_program_guard(assumptions, &facts, &condition) {
        Some(value) => vec![TruthinessPath {
            is_true: value == holds,
            facts,
            obligations,
        }],
        None => {
            let mut true_facts = facts.clone();
            add_path_fact(
                &mut true_facts,
                assumptions,
                Proposition::condition_is(condition.clone(), holds),
            )
            .expect("unknown bool truthiness fact should be consistent");
            let mut false_facts = facts;
            add_path_fact(
                &mut false_facts,
                assumptions,
                Proposition::condition_is(condition, !holds),
            )
            .expect("unknown bool truthiness fact should be consistent");
            vec![
                TruthinessPath {
                    is_true: true,
                    facts: true_facts,
                    obligations: obligations.clone(),
                },
                TruthinessPath {
                    is_true: false,
                    facts: false_facts,
                    obligations,
                },
            ]
        }
    }
}

fn truthiness_from_zero(
    is_zero: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<TruthinessPath> {
    truthiness_from_zero_test(
        is_zero,
        facts,
        obligations,
        assumptions,
        "unknown truthiness fact should be consistent",
    )
}

fn truthiness_from_zero_test(
    is_zero: StoredConditionTerm,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    inconsistent_fact: &str,
) -> Vec<TruthinessPath> {
    match decide_stored_with_facts(assumptions, &facts, &is_zero) {
        Some(is_zero) => vec![TruthinessPath {
            is_true: !is_zero,
            facts,
            obligations,
        }],
        None => {
            let mut true_facts = facts.clone();
            add_condition_path_fact(&mut true_facts, assumptions, is_zero.clone(), false)
                .expect(inconsistent_fact);
            let mut false_facts = facts;
            add_condition_path_fact(&mut false_facts, assumptions, is_zero, true)
                .expect(inconsistent_fact);
            vec![
                TruthinessPath {
                    is_true: true,
                    facts: true_facts,
                    obligations: obligations.clone(),
                },
                TruthinessPath {
                    is_true: false,
                    facts: false_facts,
                    obligations,
                },
            ]
        }
    }
}

pub(super) fn retained_truthiness_as_program_int32_paths(
    value: ExecutionValue,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    retained_program_truthiness_paths(value, facts, obligations, assumptions)
        .into_iter()
        .map(|path| ExpressionPath {
            outcome: ExpressionOutcome::Value(int32(if path.is_true { 1 } else { 0 })),
            facts: path.facts,
            obligations: path.obligations,
        })
        .collect()
}

#[cfg(test)]
mod pointer_integer_tests {
    use super::*;

    fn cast(
        value: ProgramValue,
        ty: ProgramType,
        context: &PureFactContext,
    ) -> Result<ProgramValue, RuntimeError> {
        let mut obligations = Vec::new();
        let result = cast_program_value_to_type_with_integer_origin(
            value,
            ty,
            IntegerConversion::Modular,
            &mut obligations,
            context,
            Some(Address::symbolic(Variable(991_099))),
        );
        assert!(obligations.is_empty());
        result
    }

    #[test]
    fn numeric_pointer_observation_retains_object_class_without_subobject_authority() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let root = Address::symbolic(Variable(991_085));
        let source = Pointer::new(root.clone(), ProgramType::Int32.ptr())
            .with_object_class(Some(class.clone()))
            .with_bounds(Some(SubobjectBounds::constant(root, 4)));
        let context = PureFactContext::new();
        let encoded = cast(
            ProgramValue::Pointer(source.clone()),
            ProgramType::UInt64,
            &context,
        )
        .unwrap();
        let ProgramValue::Pointer(decoded) = cast(
            encoded.numeric_value().clone(),
            ProgramType::Float64.ptr(),
            &context,
        )
        .unwrap() else {
            panic!("pointer cast")
        };
        assert_eq!(decoded.address(), source.address());
        assert_eq!(decoded.object_class(), Some(class));
        assert!(!decoded.bounds_are_known());
        assert_ne!(decoded.provenance(), source.provenance());
    }

    #[test]
    fn pointer_integer_round_trip_retains_the_complete_pointer() {
        let root = Pointer::new(
            Address::symbolic(Variable(991_001)),
            ProgramType::Int32.ptr(),
        );
        let member = root
            .clone()
            .with_bounds(Some(SubobjectBounds::constant(root.address().clone(), 4)));
        let context = PureFactContext::new();
        for ty in [ProgramType::Int64, ProgramType::UInt64] {
            for pointer in [
                member.clone(),
                member
                    .clone()
                    .with_address(member.address().offset_by_bytes(4)),
            ] {
                let word = cast(ProgramValue::Pointer(pointer.clone()), ty, &context).unwrap();
                assert_eq!(
                    cast(word.clone(), ProgramType::Int32.ptr(), &context).unwrap(),
                    ProgramValue::Pointer(pointer)
                );
                let ProgramValue::Pointer(opaque) = cast(
                    word.numeric_value().clone(),
                    ProgramType::Int32.ptr(),
                    &context,
                )
                .unwrap() else {
                    panic!("pointer")
                };
                assert!(!opaque.bounds_are_known());
                assert_ne!(opaque.provenance(), member.provenance());
            }
        }
    }

    #[test]
    fn equal_integer_bits_do_not_exchange_pointer_bounds() {
        let root = Pointer::new(
            Address::symbolic(Variable(991_002)),
            ProgramType::Int32.ptr(),
        );
        let member = root
            .clone()
            .with_bounds(Some(SubobjectBounds::constant(root.address().clone(), 4)));
        let context = PureFactContext::new();
        let root_word = cast(
            ProgramValue::Pointer(root.clone()),
            ProgramType::UInt64,
            &context,
        )
        .unwrap();
        let member_word = cast(
            ProgramValue::Pointer(member.clone()),
            ProgramType::UInt64,
            &context,
        )
        .unwrap();
        assert_eq!(root_word.numeric_value(), member_word.numeric_value());
        assert_ne!(root_word, member_word);
        assert_eq!(
            cast(root_word, ProgramType::Int32.ptr(), &context).unwrap(),
            ProgramValue::Pointer(root.clone())
        );
        assert_eq!(
            cast(member_word.clone(), ProgramType::Void.ptr(), &context).unwrap(),
            ProgramValue::Pointer(member.with_type(ProgramType::Void.ptr()))
        );
        use crate::kernel::test_terms as t;
        let variable = t::uint64_var(Variable(991_003));
        let ProgramValue::UInt64(member_bits) = member_word.numeric_value() else {
            panic!("expected the numeric uint64 member address")
        };
        let context = context.assume_condition_field(
            t::conditions::uint64_equal(variable.clone(), member_bits.operand_root().clone()),
            true,
        );
        let ProgramValue::Pointer(opaque) = cast(
            t::uint64_value(variable),
            ProgramType::Int32.ptr(),
            &context,
        )
        .unwrap() else {
            panic!("pointer")
        };
        assert!(!opaque.bounds_are_known());
        assert!(!context.pointer_provenance_match(&opaque, &root));
    }
}

#[cfg(test)]
mod pointer_integer_partial_write_tests {
    use super::*;

    #[test]
    fn a_partial_byte_write_discards_the_representation_even_when_bits_are_unchanged() {
        let context = PureFactContext::new();
        let word = cast_program_value_to_type(
            ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(995_001)),
                ProgramType::Int32.ptr(),
            )),
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut Vec::new(),
            &context,
        )
        .unwrap();
        let byte = crate::kernel::eval::byte_view::integer_cell_byte(&word, 0).unwrap();
        let cell = crate::kernel::eval::byte_view::ContainingIntegerCell {
            pointer: Address::null(),
            value: word,
            byte: 0,
        };
        let updated = crate::kernel::eval::byte_view::integer_cell_with_byte(
            &cell,
            &ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_exact_root(&byte).unwrap()),
        )
        .unwrap();
        assert!(matches!(updated, ProgramValue::UInt64(_)));
    }
}

#[cfg(test)]
mod pointer_integer_cast_identity_tests {
    use super::*;

    #[test]
    fn evaluated_complete_word_cast_checks_null_on_the_retained_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_exact_read();
        let cell = Address::symbolic(Variable(997_010));
        let read = KernelMemoryRead::at(point, &cell).written_read(LoadKind::Bits64);
        let bits = RetainedUInt64::from_read(read.clone()).unwrap();
        let source = Pointer::new(
            Address::symbolic(Variable(997_011)),
            ProgramType::UInt64.ptr(),
        );
        let null_check = StoredConditionTerm::pointer_word_is_zero(MachineOperandView::Shared(
            bits.operand_root(),
        ));
        let expression =
            ProgramExpression::value(ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(ProgramValue::UInt64(bits)),
                pointer: Box::new(source.clone()),
                kind: PointerIntegerKind::unchanged_word(),
            }));
        let exports = KernelTermExport::machine_export_count();
        for zero in [false, true] {
            let context = PureFactContext::new().assume_condition_field(null_check.clone(), zero);
            let paths = evaluate_cast_value_paths(
                &state,
                &expression,
                ProgramType::UInt64.ptr(),
                IntegerCastMode::CConversion,
                None,
                false,
                &context,
                &mut ExecutionBudget::new(),
            )
            .unwrap();
            let [path] = &paths[..] else {
                panic!("one evaluated cast");
            };
            let ExpressionOutcome::Value(value) = &path.outcome else {
                panic!("expected pointer value");
            };
            let value = value.native();
            let ProgramValue::Pointer(pointer) = value.as_ref() else {
                panic!("expected a pointer");
            };
            if zero {
                assert_eq!(pointer.address(), &Address::null());
            } else {
                assert_eq!(pointer.provenance(), source.provenance());
                let operand = pointer.integer_cast_root().expect("numeric address");
                let selected = operand.owned_integer_read().expect("selected read");
                assert_eq!(selected.identity(), read.identity());
                assert!(!operand.has_machine_leaf_output());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn identical_numeric_bits_cannot_copy_a_casts_established_bounds() {
        let source = Pointer::new(
            Address::symbolic(Variable(997_001)),
            ProgramType::Int32.ptr(),
        );
        let bits = crate::kernel::test_terms::integer_address(source.address());
        let context = PureFactContext::new();
        let cast = |origin| {
            cast_program_value_to_type_with_integer_origin(
                crate::kernel::test_terms::uint64_value(bits.clone()),
                ProgramType::Int32.ptr(),
                IntegerConversion::Modular,
                &mut Vec::new(),
                &context,
                Some(Address::symbolic(Variable(origin))),
            )
            .unwrap()
        };
        let ProgramValue::Pointer(first) = cast(997_002) else {
            panic!("pointer")
        };
        let ProgramValue::Pointer(second) = cast(997_003) else {
            panic!("pointer")
        };
        assert_eq!(first.address(), second.address());
        let context = context.assume_condition_field(
            StoredConditionTerm::reduced_pointer_equal(&first, &source.clone()),
            true,
        );
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::view_memory(
            MemoryRange::from_pointer_value(
                &source,
                &crate::kernel::test_terms::int32_literal(0),
                &crate::kernel::test_terms::int32_literal(1),
                4,
            ),
        ));
        assert!(!resources.permits_designated_memory_read(
            second.address(),
            Some(second.access_provenance()),
            4,
            &context
        ));
    }
}

#[cfg(test)]
mod packed_word_contract_tests {
    use super::*;

    fn cast(value: ProgramValue, assumptions: &PureFactContext) -> Pointer {
        let result = cast_program_value_to_type(
            value,
            ProgramType::Int32.ptr(),
            IntegerConversion::Modular,
            &mut Vec::new(),
            assumptions,
        )
        .unwrap();
        let ProgramValue::Pointer(pointer) = result else {
            panic!("pointer cast")
        };
        pointer
    }

    #[test]
    fn modulo_conversion_observes_bits_and_discards_the_word_carrier() {
        let word = ProgramValue::uint64_literal(4_294_967_297)
            .complete_word(Address::symbolic(Variable(997_030)));
        assert_eq!(
            crate::kernel::machine_integer::conversion::convert_value(
                word.clone(),
                MachineIntegerType::UInt32
            ),
            Some(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::literal(1)
            ))
        );
        assert_eq!(
            crate::kernel::machine_integer::conversion::convert_value(
                word,
                MachineIntegerType::UInt64
            ),
            Some(ProgramValue::uint64_literal(4_294_967_297))
        );
    }

    #[test]
    fn complete_word_narrowing_uses_its_numeric_equality() {
        use crate::kernel::test_terms as t;
        let bits = t::uint64_var(Variable(997_020));
        let context = PureFactContext::new().assume_condition_field(
            t::conditions::uint64_equal(bits.clone(), t::uint64_literal(41)),
            true,
        );
        let word = t::uint64_value(bits).complete_word(Address::symbolic(Variable(997_021)));
        let narrowed =
            coerce_program_value_to_type(word, ProgramType::Int32, &mut Vec::new(), &context)
                .unwrap();
        let ProgramValue::Int32(term) = narrowed.numeric_value() else {
            panic!("expected a narrowed int32")
        };
        let equal = t::conditions::int32_equal(term.operand_root().clone(), t::int32_literal(41));
        assert_eq!(
            context.decide_boolean_operand(equal.producer_view()),
            Some(true)
        );
    }

    #[test]
    fn incoming_word_carriers_need_full_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = crate::kernel::test_terms::uint64_variable_value(997_001);
        let word = bits
            .clone()
            .complete_word(Address::symbolic(Variable(997_002)));
        let other = bits.complete_word(Address::symbolic(Variable(997_003)));
        let empty = PureFactContext::new();
        let reconstructed = cast(word, &empty);
        let unrelated = cast(other, &empty);
        assert_eq!(reconstructed.address(), unrelated.address());
        assert!(!empty.pointer_provenance_match(&reconstructed, &unrelated));
        let target = Pointer::new(
            Address::symbolic(Variable(997_004)),
            ProgramType::Int32.ptr(),
        )
        .with_bounds(Some(SubobjectBounds::constant(
            Address::symbolic(Variable(997_004)),
            4,
        )));
        let numeric = empty.assume_condition_field(
            StoredConditionTerm::address_equal(
                &reconstructed.address().clone(),
                &target.address().clone(),
            ),
            true,
        );
        assert!(!numeric.pointer_provenance_match(&reconstructed, &target));
        let relation = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&reconstructed.clone(), &target.clone()),
            true,
        );
        let full = numeric.assume_proposition(relation.clone());
        assert!(full.pointer_provenance_match(&reconstructed, &target));
        assert!(!full.pointer_provenance_match(&unrelated, &target));
    }

    #[test]
    fn modified_incoming_word_tag_bits_must_be_cleared_before_casting() {
        let _session = crate::kernel::VerificationSession::enter();
        let context = PureFactContext::new();
        let word = ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_declared_variable(Variable(997_010))
                .expect("declared variable"),
        )
        .complete_word(Address::symbolic(Variable(997_011)));
        let original = cast(word.clone(), &context);
        let value_of = |paths: Vec<ExpressionPath>| {
            let [path] = paths.as_slice() else {
                panic!("one scalar result")
            };
            let ExpressionOutcome::Value(value) = &path.outcome else {
                panic!("value")
            };
            value.clone()
        };
        let tagged = value_of(super::super::operators::apply_program_bitwise_binary(
            word,
            crate::kernel::test_terms::int32_literal_value(1),
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            super::super::operators::BitwiseOperation::Or,
        ));
        assert!(
            cast_program_value_to_type(
                tagged.clone(),
                ProgramType::Int32.ptr(),
                IntegerConversion::Modular,
                &mut Vec::new(),
                &context
            )
            .is_err()
        );
        let cleared = value_of(super::super::operators::apply_program_bitwise_binary(
            tagged,
            crate::kernel::test_terms::int32_literal_value(!1),
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            super::super::operators::BitwiseOperation::And,
        ));
        let restored = cast(cleared, &context);
        assert!(context.pointer_provenance_match(&restored, &original));
        assert!(!restored.bounds_are_known());
    }
}

/// Whether the held resources permit reading the local at `pointer` whole:
/// one element of its type's width, or, for a type of unknown size, its
/// whole object.
fn local_read_permitted(
    state: &ExecutionState,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> bool {
    match value_type {
        ProgramType::Parameter(parameter) if parameter.has_abstract_size() => {
            state.resources().permits_object_access(
                &MemoryRange::access(pointer.clone(), value_type),
                false,
                assumptions,
            )
        }
        _ => resource_context_has_read(
            state.resources(),
            pointer,
            value_type.byte_width(),
            assumptions,
        ),
    }
}

#[cfg(test)]
mod checked_uint64_owning_tests {
    use super::*;

    #[test]
    fn symbolic_float_to_uint64_keeps_the_written_operation_and_bounds() {
        use crate::kernel::FloatBinaryOperator;
        use std::hash::{DefaultHasher, Hash, Hasher};

        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float64;
        let variable = KernelTerm::variable(
            crate::kernel::KernelType::Program(ProgramType::Float64),
            Variable(994_601),
        );
        let one = format.literal_from_bits(1f64.to_bits());
        let root =
            KernelTerm::float_binary(format, FloatBinaryOperator::Add, [variable, one]).unwrap();
        let mut obligations = Vec::new();
        let mut domains = Vec::new();
        let exports = KernelTermExport::float_export_count();
        let explicit = float_to_integer_conversion_value(
            &root,
            ProgramType::UInt64,
            &mut domains,
            &PureFactContext::new().retaining_written_statement_domains(),
        )
        .unwrap();
        assert_eq!(KernelTermExport::float_export_count(), exports);
        assert_eq!(domains.len(), 2);
        assert!(
            domains
                .iter()
                .all(|goal| goal.float_to_integer_bound && goal.statement_entry_required)
        );
        let value = float_to_integer_conversion_value(
            &root,
            ProgramType::UInt64,
            &mut obligations,
            &PureFactContext::new(),
        )
        .unwrap();
        assert_eq!(explicit, value);
        assert!(
            domains
                .iter()
                .zip(&obligations)
                .all(|(domain, goal)| domain.proposition == goal.proposition)
        );
        let ProgramValue::UInt64(value) = value else {
            panic!("symbolic UInt64 conversion");
        };
        assert_eq!(obligations.len(), 2);
        assert!(matches!(value.operand_root().node(),
            KernelTermNode::FloatConvert { source: ProgramType::Float64, destination: ProgramType::UInt64, operand } if operand == &root));
        assert_eq!(
            value.operand_root().numeric_conversion_parts(),
            Some(("c_float64_to_uint64".into(), &root))
        );
        // Independent written order: a unary word call (6), then its float arithmetic input (13).
        let mut expected = DefaultHasher::new();
        6isize.hash(&mut expected);
        "c_float64_to_uint64".hash(&mut expected);
        1usize.hash(&mut expected);
        13isize.hash(&mut expected);
        root.scalar_storage_key().hash(&mut expected);
        let mut retained = DefaultHasher::new();
        value.hash(&mut retained);
        assert_eq!(retained.finish(), expected.finish());
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }

    #[test]
    fn symbolic_float_casts_retain_the_source_and_both_domain_bounds() {
        use crate::kernel::{KernelType, MachineOperandView};
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new().retaining_written_statement_domains();
        let word_exports = KernelTermExport::machine_export_count();
        let float_exports = KernelTermExport::float_export_count();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let source_type = format.program_type();
            let variable =
                KernelTerm::variable(KernelType::Program(source_type), Variable(994_602));
            let read = KernelTerm::float_read(
                format,
                ExecutionState::new()
                    .begin_function_entry_memory()
                    .program_point()
                    .for_exact_read(),
                Address::symbolic(Variable(994_603)).shared().clone(),
            );
            let call =
                KernelTerm::float_call(format, "selected_float".into(), vec![(read.clone(), None)]);
            let nested = KernelTerm::float_convert(
                format,
                ProgramType::Int32,
                crate::kernel::test_terms::int32_var(Variable(994_604)),
            )
            .unwrap();
            for root in [&variable, &read, &call, &nested] {
                for target in [
                    ProgramType::Int8,
                    ProgramType::UInt8,
                    ProgramType::Int16,
                    ProgramType::UInt16,
                    ProgramType::Int32,
                    ProgramType::UInt32,
                    ProgramType::Int64,
                    ProgramType::UInt64,
                ] {
                    let mut obligations = Vec::new();
                    let result = float_to_integer_conversion_value(
                        root,
                        target,
                        &mut obligations,
                        &assumptions,
                    )
                    .expect("supported symbolic float cast");
                    assert_eq!(obligations.len(), 2);
                    assert!(
                        obligations.iter().all(
                            |goal| goal.float_to_integer_bound && goal.statement_entry_required
                        )
                    );
                    let Some((stored, MachineOperandView::Shared(converted))) =
                        result.written_integer_operand()
                    else {
                        panic!("typed integer result");
                    };
                    assert_eq!(stored.program_type(), target);
                    assert!(
                        matches!(converted.node(), KernelTermNode::FloatConvert { source, destination, operand }
                        if *source == source_type && *destination == target && operand == root)
                    );
                    // Reinterpreting an existing result must not retarget the C cast.
                    if target != ProgramType::UInt64 {
                        assert!(
                            crate::kernel::RetainedUInt64::from_operator_result(converted.clone())
                                .is_err()
                        );
                    }
                    assert!(!converted.has_cached_machine_leaf());
                }
                assert!(!root.has_cached_machine_leaf());
            }
            let mut obligations = Vec::new();
            assert!(
                float_to_integer_conversion_value(
                    &variable,
                    ProgramType::UInt128,
                    &mut obligations,
                    &assumptions,
                )
                .is_none()
            );
            assert!(obligations.is_empty());
        }
        assert_eq!(KernelTermExport::machine_export_count(), word_exports);
        assert_eq!(KernelTermExport::float_export_count(), float_exports);
    }

    #[test]
    fn checked_uint64_owning_pointer_cast_keeps_exact_provenance() {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let addr = Address::symbolic(Variable(1_033_964));
        let pointer = Pointer::new(addr.clone(), ProgramType::Int32.ptr());
        let exports = KernelTermExport::machine_export_count();
        let mut obligations = Vec::new();
        let integer = cast_program_value_to_type(
            ProgramValue::Pointer(pointer.clone()),
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .unwrap();
        let ProgramValue::PointerInteger(record) = &integer else {
            panic!("complete pointer representation");
        };
        assert!(matches!(record.kind, PointerIntegerKind::Exact));
        assert_eq!(record.pointer.as_ref(), &pointer);
        assert!(integer.written_integer_operand().is_none());
        let (carrier, view) = integer.numeric_value().written_integer_operand().unwrap();
        assert_eq!(carrier, MachineIntegerType::UInt64);
        assert!(
            view.integer_address()
                .unwrap()
                .same_written_producer(addr.shared())
        );
        let back = cast_program_value_to_type(
            integer,
            ProgramType::Int32.ptr(),
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .unwrap();
        assert_eq!(back, ProgramValue::Pointer(pointer));
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_uint64_owning_symbolic_boolean_cast_keeps_truth() {
        let _session = crate::kernel::VerificationSession::enter();
        let guard = StoredConditionTerm::variable(Variable(1_033_965));
        let boolean = ProgramValue::of_stored_bool(guard.clone());
        let exports = KernelTermExport::machine_export_count();
        let mut obligations = Vec::new();
        let cast = coerce_program_value_to_type(
            boolean,
            ProgramType::UInt64,
            &mut obligations,
            &PureFactContext::new(),
        )
        .unwrap();
        let Some((MachineIntegerType::UInt64, MachineOperandView::Shared(root))) =
            cast.written_integer_operand()
        else {
            panic!("retained UInt64 result");
        };
        let KernelTermNode::BoolCast {
            destination,
            operand,
        } = root.node()
        else {
            panic!("selected Boolean cast");
        };
        assert_eq!(*destination, MachineIntegerType::UInt64);
        assert_eq!(operand, &guard.kernel_operand());
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checked_uint64_owning_chained_uint8_read_cast_keeps_word32_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let address = Address::symbolic(Variable(1_033_966));
        let read =
            crate::kernel::KernelMemoryRead::at(point, &address).written_read(LoadKind::UInt8);
        let byte = ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_read(read).expect("selected UInt8 read"),
        );
        let exports = KernelTermExport::machine_export_count();
        let mut obligations = Vec::new();
        let as_u32 = cast_program_value_to_type(
            byte,
            ProgramType::UInt32,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .expect("uint8 read widens to uint32");
        assert!(matches!(as_u32, ProgramValue::UInt32(_)));
        let as_u64 = cast_program_value_to_type(
            as_u32,
            ProgramType::UInt64,
            IntegerConversion::Modular,
            &mut obligations,
            &assumptions,
        )
        .expect("widened uint8 read widens to uint64");
        assert!(matches!(as_u64, ProgramValue::UInt64(_)));
        assert!(obligations.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod integer_to_float_tests {
    use super::*;

    /// The folded `c_<source>_to_<float>` conversion root this producer
    /// must build.
    fn written_conversion(value: &ProgramValue, target: ProgramType) -> ProgramValue {
        let (format, operand) = value
            .written_integer_operand()
            .expect("an integer producer");
        let operand = KernelTerm::written_machine_operand_view(format, operand);
        let root = KernelTerm::numeric_conversion_folded(value.program_type(), target, operand)
            .expect("an integer-to-float conversion");
        ExecutionValue::Shared(root).into_native()
    }

    fn root(value: &ProgramValue) -> KernelTerm {
        match value {
            ProgramValue::Float32(value) => value.root().clone(),
            ProgramValue::Float64(value) => value.root().clone(),
            _ => unreachable!("float value"),
        }
    }

    #[test]
    fn an_integer_converts_to_the_written_conversion_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |ty, index| KernelTerm::variable(KernelType::Program(ty), Variable(index));
        let values = [
            crate::kernel::test_terms::int32_literal_value(0),
            crate::kernel::test_terms::int32_literal_value(7),
            crate::kernel::test_terms::int32_literal_value(-3i32 as u32),
            crate::kernel::test_terms::int32_literal_value(i32::MIN as u32),
            crate::kernel::test_terms::int32_literal_value(16_777_217),
            ProgramValue::from_word32_root(&crate::kernel::test_terms::machine_literal(
                MachineIntegerType::UInt32,
                u128::from(u32::MAX),
            ))
            .unwrap(),
            ProgramValue::int64_literal(-(1 << 60) + 1),
            ProgramValue::uint64_literal(u64::MAX),
            crate::kernel::test_terms::int32_variable_value(996_101),
            ProgramValue::from_word32_root(&variable(ProgramType::UInt32, 996_102)).unwrap(),
            ProgramValue::from_narrow_root(&variable(ProgramType::Int16, 996_103)).unwrap(),
            ProgramValue::from_narrow_root(&variable(ProgramType::UInt8, 996_104)).unwrap(),
            ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_exact_root(&variable(
                    ProgramType::Int64,
                    996_105,
                ))
                .unwrap(),
            ),
            ProgramValue::UInt64(
                RetainedUInt64::from_exact_root(&variable(ProgramType::UInt64, 996_106)).unwrap(),
            ),
        ];
        for value in values {
            for target in [ProgramType::Float32, ProgramType::Float64] {
                let converted = integer_to_float_value(value.clone(), target).unwrap();
                let written = written_conversion(&value, target);
                assert_eq!(converted, written, "{value:?} to {target:?}");
                assert_eq!(root(&converted), root(&written), "{value:?} to {target:?}");
            }
        }
    }
}

#[test]
fn promotion_preserves_the_source_and_selects_the_destination_cast() {
    use crate::kernel::{KernelTermExport, MachineCastSpelling as E, MachineIntegerType as T};
    let _session = crate::kernel::VerificationSession::enter();
    let exports = KernelTermExport::machine_export_count();
    for (index, source) in [T::Int8, T::UInt8, T::Int16, T::UInt16, T::Int32, T::UInt32]
        .into_iter()
        .enumerate()
    {
        let variable = Variable(997_100 + index as u64);
        let value = source.symbolic_value(variable);
        let operand = crate::kernel::test_terms::machine_variable(source, variable);
        for destination in [T::Int32, T::UInt32, T::Int64, T::UInt64] {
            let expected = match (source, destination) {
                (T::UInt32, T::Int32) => None,
                _ if source == destination => Some(operand.clone()),
                _ => {
                    let spelling = match (source, destination) {
                        (T::Int32, T::Int64) => E::Int64From32,
                        (T::Int32, T::UInt64) => E::UInt64FromInt32,
                        (T::UInt32, T::Int64) => E::Int64FromUInt32,
                        (T::UInt32, T::UInt64) => E::UInt64From32,
                        _ => E::Generic,
                    };
                    Some(KernelTerm::machine_cast_shared(
                        spelling,
                        source,
                        destination,
                        operand.clone(),
                    ))
                }
            };
            assert_eq!(
                promote_program_path_root(&value, destination),
                expected,
                "{source:?} -> {destination:?}"
            );
        }
        assert!(!operand.has_cached_machine_leaf());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
