//! Allocation-independent written syntax at the certification boundary.
//! No arithmetic observation, fact lookup, or read resolution. Selected native
//! adapters preserve the existing certification admission policy.
use super::*;
use crate::kernel::spec::program_value_bitvector_input as scalar;
use crate::kernel::{KernelTermNode as N, PureFunctionArgument as A, WrittenWordSlot};
use std::collections::HashSet;
mod pointers;

#[derive(Clone, Copy)]
enum CallArgument<'a> {
    Native(&'a A),
    Shared(&'a KernelTerm),
    Scalar(ProgramType, Operand<'a>),
}

enum CallArguments<'a> {
    Stored(&'a [crate::kernel::ApplicationSlot]),
    Shared(&'a [KernelTerm]),
    // A float value preserves which machine arguments were already
    // observations. Other scalar arguments follow value admission rules.
    FloatValues(&'a [KernelTerm], &'a [Option<SharedMachineIntegerTerm>]),
    Captured(&'a crate::kernel::SharedPureApplication),
}

impl<'a> CallArguments<'a> {
    fn len(&self) -> usize {
        match self {
            Self::Stored(slots) => slots.len(),
            Self::Shared(arguments) | Self::FloatValues(arguments, _) => arguments.len(),
            Self::Captured(application) => application.arity(),
        }
    }

    fn argument(&self, index: usize, retained_width: bool) -> Option<CallArgument<'a>> {
        Some(match self {
            Self::Stored(slots) => return CallArgument::from_input(slots[index].view()),
            Self::Shared(arguments) => CallArgument::Shared(&arguments[index]),
            Self::FloatValues(arguments, observations) => {
                if let Some(machine) = &observations[index] {
                    return Some(CallArgument::Shared(machine.arithmetic_root()));
                }
                let root = &arguments[index];
                if let Some(argument) = root.written_argument() {
                    return Some(CallArgument::Native(argument));
                }
                match root.ty() {
                    KernelType::Program(ty)
                        if MachineIntegerType::from_program_type(*ty).is_some()
                            || KernelFloatType::from_program_type(*ty).is_some() =>
                    {
                        CallArgument::Scalar(*ty, Operand::Shared(root))
                    }
                    _ => CallArgument::Shared(root),
                }
            }
            Self::Captured(application) => {
                if let Some(source) = application.written_machine_argument(index) {
                    // Captured slots keep the written reading even when their public
                    // argument would be returned as a shared machine producer.
                    if source.program_type() != ProgramType::UInt64
                        && let Some(root) = application.retained_match_argument(index)
                    {
                        return Some(CallArgument::Shared(root));
                    }
                    return Some(CallArgument::Scalar(
                        source.program_type(),
                        Operand::Shared(source.written_operand_root()?),
                    ));
                }
                let argument = CallArgument::from_input(application.argument_slot(index)?)?;
                // Width comparison boxes both floats under its exact argument
                // rule. Keep the selected producer until that comparison.
                if retained_width
                    && let CallArgument::Scalar(ty, Operand::Shared(root)) = argument
                    && KernelFloatType::from_program_type(ty).is_some()
                {
                    return Some(CallArgument::Shared(root));
                }
                argument
            }
        })
    }

    fn uses_retained_width_rules(&self) -> bool {
        matches!(self, Self::Shared(_))
    }
}

impl<'a> CallArgument<'a> {
    fn from_input(input: crate::kernel::ApplicationArgumentView<'a>) -> Option<Self> {
        use crate::kernel::ApplicationArgumentView;
        match input {
            ApplicationArgumentView::Descriptor(argument) => Some(Self::Native(argument)),
            ApplicationArgumentView::Scalar(source) => {
                if source.is_pointer_integer() {
                    return None;
                }
                let operand = match source.value() {
                    crate::kernel::ExecutionValue::Shared(root) => Operand::Shared(root),
                    crate::kernel::ExecutionValue::Native(value) => scalar(value)?,
                };
                Some(Self::Scalar(source.program_type(), operand))
            }
        }
    }

    fn retained_uint64(source: &'a crate::kernel::RetainedProgramValue) -> Option<Self> {
        if source.program_type() != ProgramType::UInt64 || source.is_pointer_integer() {
            return None;
        }
        Some(Self::Scalar(
            ProgramType::UInt64,
            Operand::Shared(source.written_operand_root()?),
        ))
    }

    fn selected_uint64(self) -> Option<Self> {
        let Self::Shared(root) = self else {
            return None;
        };
        if root.ty() != &KernelType::Program(ProgramType::UInt64) {
            return None;
        }
        if let Some(source) = root.written_scalar_slot() {
            return Self::retained_uint64(source);
        }
        if let N::ImportedScalar(input) = root.node()
            && input.exact_machine_read().is_some()
        {
            return Some(Self::Scalar(ProgramType::UInt64, Operand::Shared(root)));
        }
        None
    }

    fn is_boxed_word(self) -> bool {
        matches!(
            self,
            Self::Native(A::Descriptor(_) | A::Expression(_)) | Self::Scalar(_, Operand::Shared(_))
        )
    }

    fn retained(self) -> Self {
        if let Some(argument) = self.selected_uint64() {
            return argument;
        }
        let Self::Shared(root) = self else {
            return self;
        };
        match root.node() {
            N::ObservedPointer(value) => Self::Shared(value.source()).retained(),
            N::ImportedScalar(input) => Self::Scalar(input.carrier(), Operand::Shared(root)),
            _ => root.written_argument().map_or(self, Self::Native),
        }
    }

    fn is_mathematical_integer(self) -> bool {
        match self.retained() {
            Self::Native(A::Integer(_)) => true,
            Self::Shared(root) => root.ty() == &KernelType::Integer,
            _ => false,
        }
    }

    fn floating_read(
        self,
    ) -> Option<(
        ProgramType,
        &'a ProgramPoint,
        &'a crate::kernel::SharedAddress,
        crate::kernel::LoadKind,
    )> {
        let (ty, operand) = self.retained().scalar_operand()?;
        let format = crate::kernel::KernelFloatType::from_program_type(ty)?;
        if let Operand::Shared(root) = operand
            && let N::FloatRead(read) = root.node()
        {
            let (point, cell) = read.parts();
            return Some((ty, point, cell, format.load_kind()));
        }
        let (point, cell, kind) = operand.written_read_parts()?;
        Some((ty, point, cell.shared(), kind))
    }

    fn floating_literal(
        self,
    ) -> Option<(crate::kernel::KernelFloatType, (MachineIntegerType, u128))> {
        use crate::kernel::FloatOperandView;

        let (ty, operand) = self.retained().scalar_operand()?;
        let format = crate::kernel::KernelFloatType::from_program_type(ty)?;
        let literal = match operand {
            Operand::Shared(root) => FloatOperandView::from_shared(root)?.literal(),
        }?;
        Some((format, literal))
    }

    fn scalar_operand(self) -> Option<(ProgramType, Operand<'a>)> {
        match self {
            Self::Scalar(ty, word) => Some((ty, word)),
            Self::Native(crate::kernel::program_argument!(value)) => {
                Some((value.program_type(), scalar(value)?))
            }
            Self::Native(A::SharedMachine(crate::kernel::MachineCallArgument(value))) => {
                Some((value.ty().program_type(), value.operand_view()))
            }
            Self::Shared(root) => match root.ty() {
                KernelType::Program(ty)
                    if MachineIntegerType::from_program_type(*ty).is_some()
                        || crate::kernel::KernelFloatType::from_program_type(*ty).is_some() =>
                {
                    Some((*ty, Operand::Shared(root)))
                }
                _ => None,
            },
            _ => None,
        }
    }
}

#[derive(Default)]
struct Comparison {
    seen: HashSet<(u64, u64)>,
    widths_seen: HashSet<(u64, u64)>,
}

pub(super) fn conditions_equal(left: &StoredConditionTerm, right: &StoredConditionTerm) -> bool {
    Comparison::default().condition(left, right)
}

pub(super) fn algebraic_equal(left: &AlgebraicTerm, right: &AlgebraicTerm) -> bool {
    Comparison::default().algebraic(left, right)
}

pub(super) fn stored_algebraic_equal(
    left: &StoredAlgebraicTerm,
    right: &StoredAlgebraicTerm,
) -> bool {
    let mut comparison = Comparison::default();
    match (left.root(), right.root()) {
        (Some(left), Some(right)) => comparison.common_algebraic(left, right),
        (Some(left), None) => comparison.mixed_algebraic(left, right.old_form()),
        (None, Some(right)) => comparison.mixed_algebraic(right, left.old_form()),
        (None, None) => algebraic_equal(left.old_form(), right.old_form()),
    }
}

impl Comparison {
    fn algebraic(&mut self, left: &AlgebraicTerm, right: &AlgebraicTerm) -> bool {
        use crate::kernel::AlgebraicTermNode as T;
        crate::instrumentation::record_deterministic_work(1);
        if left.algebraic_type != right.algebraic_type {
            return false;
        }
        match (&left.node, &right.node) {
            (T::TypeValue(a), T::TypeValue(b)) => a == b,
            (T::Variable(a), T::Variable(b)) => a == b,
            (
                T::PureFunctionApplication {
                    name: an,
                    arguments: aa,
                },
                T::PureFunctionApplication {
                    name: bn,
                    arguments: ba,
                },
            ) => {
                an == bn
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba).all(|(a, b)| self.argument(a, b))
            }
            (
                T::MemoryLoad {
                    point: am,
                    pointer: ap,
                },
                T::MemoryLoad {
                    point: bm,
                    pointer: bp,
                },
            ) => am.read_key() == bm.read_key() && self.pointer(ap, bp),
            // Match/conditional/constructor payloads keep their existing
            // certification route. This boundary admits only call syntax.
            _ => false,
        }
    }
    fn condition(&mut self, left: &StoredConditionTerm, right: &StoredConditionTerm) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        let (Some((a, ar, lhs)), Some((b, br, rhs))) = (
            left.producer_view().comparison(),
            right.producer_view().comparison(),
        ) else {
            return false;
        };
        a == b
            && ar == br
            && lhs.into_iter().zip(rhs).all(|(left, right)| {
                // A comparison admits the same written operands as a bounds width.
                // In particular, sharing a compound root cannot admit a refused operation.
                self.machine_operands(left, right, true)
            })
    }

    fn machine(&mut self, left: Operand<'_>, right: Operand<'_>) -> bool {
        self.machine_operands(left, right, false)
    }

    /// A bounds width has written syntax even when a rewrite supplies only a
    /// kernel operand. Identical roots do not admit an unsupported width.
    fn machine_operands(&mut self, left: Operand<'_>, right: Operand<'_>, width: bool) -> bool {
        self.machine_operands_at_boundary(left, right, width, [false; 2])
    }

    fn machine_operands_at_boundary(
        &mut self,
        left: Operand<'_>,
        right: Operand<'_>,
        width: bool,
        boxed: [bool; 2],
    ) -> bool {
        let mut pending = vec![(left, right, boxed)];
        while let Some((left, right, [left_boxed, right_boxed])) = pending.pop() {
            // A stored float was certified as a value all the way through
            // its conversions and choices. Equal root IDs alone cannot admit
            // unsupported syntax below one of those operators.
            let (left, right) = if width {
                let (Some(a), Some(b)) = (width_operand(left), width_operand(right)) else {
                    return false;
                };
                (a, b)
            } else {
                (left, right)
            };
            let float_value = |boxed: bool, operand| {
                boxed
                    && matches!(operand, Operand::Shared(root)
                    if crate::kernel::FloatOperandView::from_shared(root).is_some())
            };
            let floats = [
                float_value(left_boxed, left),
                float_value(right_boxed, right),
            ];
            crate::instrumentation::record_deterministic_work(1);
            // A boxed program value was subject to the written grammar even
            // when both boxes held the same word. Preserve that admission.
            if !left_boxed
                && !right_boxed
                && let (Operand::Shared(a), Operand::Shared(b)) = (left, right)
            {
                if width {
                    if !self.widths_seen.insert((a.id(), b.id())) {
                        continue;
                    }
                } else {
                    if a.ty() != b.ty() {
                        return false;
                    }
                    if a == b || !self.seen.insert((a.id(), b.id())) {
                        continue;
                    }
                }
            }
            let registered_read = |operand: Operand<'_>| matches!(operand, Operand::Shared(root) if root.owned_integer_read().is_some());
            if registered_read(left) || registered_read(right) {
                let (Some(a), Some(b)) = (left.written_read_point(), right.written_read_point())
                else {
                    return false;
                };
                if !self.same_read(a, b) {
                    return false;
                }
                continue;
            }
            let retained_leaf = |operand: Operand<'_>| {
                matches!(operand, Operand::Shared(root)
                    if matches!(root.node().written_word_slot(), Some(WrittenWordSlot::Leaf(..))))
            };
            if retained_leaf(left) || retained_leaf(right) {
                use crate::kernel::WrittenMachineLeaf as Leaf;
                match (left.written_leaf(), right.written_leaf()) {
                    (Some(Leaf::Literal(a, bits_a)), Some(Leaf::Literal(b, bits_b)))
                        if (a, bits_a) == (b, bits_b) => {}
                    (Some(Leaf::Variable(a)), Some(Leaf::Variable(b))) if a == b => {}
                    _ => return false,
                }
                continue;
            }
            // An opaque observation has the same argument admission as the
            // native mixed call it represents. Pair it before generic shape
            // probes request the complete written word.
            let observed_call = |operand| {
                matches!(operand, Operand::Shared(root)
                    if matches!(root.node(), N::MachineObservationInput { observation, .. }
                        if observation.captured_machine_application().is_some()))
            };
            if (observed_call(left) || observed_call(right))
                && let (Some(a), Some(b)) = (
                    numeric_call(left, floats[0], width),
                    numeric_call(right, floats[1], width),
                )
            {
                if !self.numeric_calls_equal(a, b, width) {
                    return false;
                }
                continue;
            }
            if !width
                && let (Some((a, left_arms)), Some((b, right_arms))) =
                    (left.conditional_view(), right.conditional_view())
            {
                // A typed choice requires the same retained guard. Written
                // choices admit only the guards the native certificate checks.
                let typed = |view| matches!(view, Operand::Shared(root) if matches!(root.node(), N::If { .. }));
                let equal = match (typed(left) && !floats[0], typed(right) && !floats[1]) {
                    (true, true) => matches!((a, b),
                        (crate::kernel::BooleanOperandView::Shared(a), crate::kernel::BooleanOperandView::Shared(b)) if a == b),
                    (false, false) => match (a.variable(), b.variable()) {
                        (Some(a), Some(b)) => a == b,
                        (None, None) if a.constant().is_some() => a.constant() == b.constant(),
                        (None, None) => self.condition(&a.stored_field(), &b.stored_field()),
                        _ => false,
                    },
                    _ => false,
                };
                if !equal {
                    return false;
                }
                pending.extend(
                    left_arms
                        .into_iter()
                        .zip(right_arms)
                        .map(|(a, b)| (a, b, floats)),
                );
                continue;
            }
            // A machine export reads the explicitly stored input at these
            // wrappers. In particular it does not turn a raw variable into a read.
            // A stored mixed call has the same argument policy as a
            // descriptor call. Typed calls below still apply their own
            // width rules to each selected argument.
            let stored = |view| {
                matches!(view, Operand::Shared(root) if
                        root.node().written_word_mixed_call().is_some()
                        || matches!(root.node(), N::MachineObservationInput { .. }))
            };
            if stored(left)
                && stored(right)
                && let (Some((an, aa)), Some((bn, ba))) = (left.mixed_call(), right.mixed_call())
            {
                if an != bn || aa.len() != ba.len() {
                    return false;
                }
                for (a, b) in aa.zip(ba) {
                    let (Some(a), Some(b)) =
                        (CallArgument::from_input(a), CallArgument::from_input(b))
                    else {
                        return false;
                    };
                    if !self.call_argument(a, b) {
                        return false;
                    }
                }
                continue;
            }
            if width && has_stored_spelling(left) && has_stored_spelling(right) {
                if !self.machine_operands_at_boundary(left, right, false, [true; 2]) {
                    return false;
                }
                continue;
            }
            if width && let Some((guard, arms)) = left.conditional_view() {
                let Some((other, others)) = right.conditional_view() else {
                    return false;
                };
                if !self.width_guards(guard, other) {
                    return false;
                }
                pending.extend(
                    arms.into_iter()
                        .zip(others)
                        .map(|(a, b)| (a, b, [false; 2])),
                );
                continue;
            }
            if matches!(left, Operand::Shared(root) if matches!(root.node(), N::FloatConvert { .. }))
                || matches!(right, Operand::Shared(root) if matches!(root.node(), N::FloatConvert { .. }))
            {
                let (Some((a, av)), Some((b, bv))) =
                    (numeric_conversion(left), numeric_conversion(right))
                else {
                    return false;
                };
                if a != b {
                    return false;
                }
                pending.push((av, bv, floats));
                continue;
            }
            if let (Some((an, aa)), Some((bn, ba))) = (left.word_call(), right.word_call()) {
                if an != bn || aa.len() != ba.len() {
                    return false;
                }
                // Word arguments inherit the admission policy of a stored
                // call. Identical unsupported children still need to fail.
                let stored = [left_boxed, right_boxed];
                pending.extend(aa.iter().zip(ba.iter()).map(|(a, b)| (a, b, stored)));
                continue;
            }
            // Common machine calls use the same argument reader as retained
            // float calls. Do not build a native call merely to compare it.
            let retained_call = |view| {
                matches!(view, Operand::Shared(root)
                if matches!(root.node(), N::FloatCall(_))
                    || matches!(root.node(), N::Call { .. })
                        && matches!(root.ty(), KernelType::Program(ty)
                            if MachineIntegerType::from_program_type(*ty).is_some()))
            };
            if retained_call(left) || retained_call(right) {
                let (Some(a), Some(b)) = (
                    numeric_call(left, floats[0], width),
                    numeric_call(right, floats[1], width),
                ) else {
                    return false;
                };
                if !self.numeric_calls_equal(a, b, width) {
                    return false;
                }
                continue;
            }
            // Native Integer-to-machine syntax is not admitted by this
            // comparison route. Keep that refusal without exporting its Integer
            // operand; the shared/shared identity shortcut above is unchanged.
            if [left, right].into_iter().any(|view| {
                matches!(view, Operand::Shared(root) if matches!(root.node(), N::IntegerToMachine { .. }))
            }) {
                return false;
            }
            // The selected float atoms have direct readers below. Other float inputs
            // retain the same admission as their written syntax.
            // Value matches use written equality of the whole scrutinee,
            // declarations and bodies. Their stored keys retain that syntax.
            if floats == [true, true]
                && let (Operand::Shared(a), Operand::Shared(b)) = (left, right)
                && matches!((a.node(), b.node()), (N::Match(_), N::Match(_)))
            {
                if a.scalar_storage_key() != b.scalar_storage_key() {
                    return false;
                }
                continue;
            }
            let atom = |view| match view {
                Operand::Shared(root)
                    if let Some(float) = crate::kernel::FloatOperandView::from_shared(root) =>
                {
                    match float.scalar_operand() {
                        Err(input) => Some(input),
                        Ok(crate::kernel::FloatOperandView::Shared(input))
                            if matches!(
                                input.node(),
                                N::FloatRead(_) | N::FloatLiteral { .. } | N::Variable(_)
                            ) =>
                        {
                            Some(Operand::Shared(input))
                        }
                        _ => None,
                    }
                }
                view => Some(view),
            };
            let (Some(left), Some(right)) = (atom(left), atom(right)) else {
                return false;
            };
            if let (Some((af, ao, [al, ar])), Some((bf, bo, [bl, br]))) =
                (left.binary(), right.binary())
            {
                if af != bf || ao != bo {
                    return false;
                }
                if !width && left_boxed && right_boxed {
                    // Written binary children retain typed handles. Admission
                    // still checks the written width grammar at both children.
                    if !self.machine_operands(al, bl, true) || !self.machine_operands(ar, br, true)
                    {
                        return false;
                    }
                    continue;
                }
                pending.extend([(al, bl, [false; 2]), (ar, br, [false; 2])]);
                continue;
            }
            if let (Some((ae, af, at, a)), Some((be, bf, bt, b))) = (left.cast(), right.cast()) {
                if (ae, af, at) != (be, bf, bt) {
                    return false;
                }
                pending.push((a, b, [left_boxed, right_boxed]));
                continue;
            }
            if let (Some((af, ao, a)), Some((bf, bo, b))) = (left.unary(), right.unary()) {
                if (af, ao) != (bf, bo) {
                    return false;
                }
                pending.push((a, b, [false; 2]));
                continue;
            }
            let literal = |value: Operand<'_>| match value {
                Operand::Shared(root) if let N::FloatLiteral { carrier, bits } = root.node() => {
                    Some((*carrier, *bits))
                }
                _ => value.written_literal_bits(),
            };
            if let (Some(a), Some(b)) = (literal(left), literal(right)) {
                if a != b {
                    return false;
                }
                continue;
            }
            if let (Some(a), Some(b)) = (left.variable(), right.variable()) {
                if a != b {
                    return false;
                }
                continue;
            }
            if left.fold().is_some()
                || right.fold().is_some()
                || left.is_match()
                || right.is_match()
            {
                if !crate::kernel::machine_operand_syntax_cmp(left, right).is_eq() {
                    return false;
                }
                continue;
            }
            // Only a written input or the selected read can reach these last
            // two syntax cases. Reading the descriptor keeps its cache empty.
            let descriptor = |view| {
                if let Operand::Shared(root) = view
                    && let N::FloatRead(read) = root.node()
                {
                    let (point, address) = read.parts();
                    let format = crate::kernel::FloatOperandView::from_shared(root)?.format();
                    return Some((point, address.export().ok()?, format.load_kind()));
                }
                if let Operand::Shared(root) = view
                    && !matches!(
                        root.node(),
                        N::MemoryLoad { .. }
                            | N::MachineObservationInput { .. }
                            | N::WrittenMachine(_)
                    )
                    && !matches!(
                        root.node().written_word_slot(),
                        Some(WrittenWordSlot::Read(..))
                    )
                {
                    return None;
                }
                view.written_read_point()
            };
            let (Some(a), Some(b)) = (descriptor(left), descriptor(right)) else {
                return false;
            };
            if !self.same_read(a, b) {
                return false;
            }
        }
        true
    }

    fn numeric_calls_equal(
        &mut self,
        (left, a): (&str, CallArguments<'_>),
        (right, b): (&str, CallArguments<'_>),
        width: bool,
    ) -> bool {
        let retained_width =
            width && (a.uses_retained_width_rules() || b.uses_retained_width_rules());
        left == right
            && a.len() == b.len()
            && (0..a.len()).all(|index| {
                let (Some(a), Some(b)) = (
                    a.argument(index, retained_width),
                    b.argument(index, retained_width),
                ) else {
                    return false;
                };
                if retained_width {
                    self.width_call_argument(a, b)
                } else {
                    self.call_argument(a, b)
                }
            })
    }

    fn same_read(
        &mut self,
        (am, ap, ak): (&ProgramPoint, Address, crate::kernel::LoadKind),
        (bm, bp, bk): (&ProgramPoint, Address, crate::kernel::LoadKind),
    ) -> bool {
        ak == bk && Self::same_read_version(am, bm) && self.pointer(&ap, &bp)
    }

    fn same_read_version(left: &ProgramPoint, right: &ProgramPoint) -> bool {
        left.read_version_id() == right.read_version_id()
            && left.seen_memory().arena_id() == right.seen_memory().arena_id()
    }

    /// Call slots that would export as a program word compare under the same
    /// width policy as their parent. Explicit mixed-sort slots keep the native
    /// argument admission rules, including the SharedMachine distinction.
    fn width_call_argument(&mut self, left: CallArgument<'_>, right: CallArgument<'_>) -> bool {
        let (left, right) = (
            left.selected_uint64().unwrap_or(left),
            right.selected_uint64().unwrap_or(right),
        );
        fn program_word(arg: CallArgument<'_>) -> Option<(ProgramType, Operand<'_>)> {
            match arg {
                CallArgument::Scalar(ty, word)
                    if MachineIntegerType::from_program_type(ty).is_some() =>
                {
                    Some((ty, word))
                }
                CallArgument::Native(crate::kernel::program_argument!(value)) => {
                    let (format, word) = value.written_integer_operand()?;
                    Some((format.program_type(), word))
                }
                CallArgument::Shared(root) => {
                    let KernelType::Program(ty) = root.ty() else {
                        return None;
                    };
                    MachineIntegerType::from_program_type(*ty)?;
                    if let Some(input) = root.written_argument() {
                        return program_word(CallArgument::Native(input));
                    }
                    Some((*ty, Operand::Shared(root)))
                }
                _ => None,
            }
        }
        if let (Some((at, a)), Some((bt, b))) = (program_word(left), program_word(right)) {
            let boxed = [left, right].map(CallArgument::is_boxed_word);
            return at == bt && self.machine_operands_at_boundary(a, b, boxed != [true; 2], boxed);
        }
        // The written comparison has no Integer argument rule. Refuse before
        // requesting the other slot's value, even when it is a complete call.
        if left.is_mathematical_integer()
            || right.is_mathematical_integer()
            || matches!(left, CallArgument::Scalar(..))
            || matches!(right, CallArgument::Scalar(..))
        {
            return false;
        }
        if let (Some(left), Some(right)) = (left.floating_literal(), right.floating_literal()) {
            return left == right;
        }
        if let (Some((at, ap, ac, ak)), Some((bt, bp, bc, bk))) =
            (left.floating_read(), right.floating_read())
        {
            return at == bt
                && ak == bk
                && Self::same_read_version(ap, bp)
                && self.shared_addresses(ac, bc);
        }
        if let (Some((at, a)), Some((bt, b))) = (left.scalar_operand(), right.scalar_operand())
            && KernelFloatType::from_program_type(at).is_some()
            && KernelFloatType::from_program_type(bt).is_some()
        {
            // Both floats would be boxed by the exact argument adapter.
            return at == bt && self.machine_operands_at_boundary(a, b, false, [true; 2]);
        }
        fn exact(arg: CallArgument<'_>) -> std::borrow::Cow<'_, A> {
            match arg {
                CallArgument::Native(arg) => std::borrow::Cow::Borrowed(arg),
                CallArgument::Shared(root) => match root.written_argument() {
                    Some(arg) => std::borrow::Cow::Borrowed(arg),
                    None => std::borrow::Cow::Owned(
                        crate::kernel::KernelTermExport::default()
                            .argument(root)
                            .expect("machine width call argument"),
                    ),
                },
                CallArgument::Scalar(..) => {
                    unreachable!("scalar is unpacked only during admission")
                }
            }
        }
        self.argument(&exact(left), &exact(right))
    }

    fn width_guards(
        &mut self,
        left: crate::kernel::BooleanOperandView<'_>,
        right: crate::kernel::BooleanOperandView<'_>,
    ) -> bool {
        if let Some(variable) = left.variable() {
            return right.variable() == Some(variable);
        }
        if let Some(constant) = left.constant() {
            return right.constant() == Some(constant);
        }
        let (Some((af, ar, a)), Some((bf, br, b))) = (left.comparison(), right.comparison()) else {
            return false;
        };
        af == bf
            && ar == br
            && a.into_iter()
                .zip(b)
                .all(|(a, b)| self.machine_operands(a, b, true))
    }

    fn call_argument(&mut self, left: CallArgument<'_>, right: CallArgument<'_>) -> bool {
        use CallArgument::{Native, Scalar, Shared};
        let (left, right) = (left.retained(), right.retained());
        // Only literals and raw C Boolean variables have an admitted word
        // reading here. Other logical roots become native BoolCast syntax,
        // which this route refuses; do not export their condition to refuse it.
        if let Shared(root) = left
            && matches!(
                root.ty(),
                KernelType::Bool | KernelType::Program(ProgramType::Bool)
            )
        {
            let Some(byte) = boolean_argument_byte(root) else {
                return false;
            };
            return self.call_argument(Scalar(ProgramType::Bool, byte.operand_view()), right);
        }
        if let Shared(root) = right
            && matches!(
                root.ty(),
                KernelType::Bool | KernelType::Program(ProgramType::Bool)
            )
        {
            let Some(byte) = boolean_argument_byte(root) else {
                return false;
            };
            return self.call_argument(left, Scalar(ProgramType::Bool, byte.operand_view()));
        }
        if let Some(equal) = self.pointer_arguments(left, right) {
            return equal;
        }
        match (left, right) {
            (Scalar(..), _) | (_, Scalar(..)) => {
                let (Some((a_type, a)), Some((b_type, b))) =
                    (left.scalar_operand(), right.scalar_operand())
                else {
                    return false;
                };
                a_type == b_type
                    && self.machine_operands_at_boundary(
                        a,
                        b,
                        false,
                        [left, right].map(CallArgument::is_boxed_word),
                    )
            }
            (Native(a), Native(b)) => self.argument(a, b),
            (Shared(a), Shared(b)) if matches!(a.ty(), KernelType::Algebraic(_)) => {
                self.common_algebraic(a, b)
            }
            (Shared(a), Native(A::Algebraic(b))) | (Native(A::Algebraic(b)), Shared(a)) => {
                self.mixed_algebraic(a, b)
            }
            (Shared(a), Shared(b))
                if a.ty() == b.ty()
                    && matches!(a.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some() || crate::kernel::KernelFloatType::from_program_type(*ty).is_some()) =>
            {
                self.machine(Operand::Shared(a), Operand::Shared(b))
            }
            (Shared(a), Native(A::SharedMachine(crate::kernel::MachineCallArgument(b))))
            | (Native(A::SharedMachine(crate::kernel::MachineCallArgument(b))), Shared(a)) => {
                a.ty() == &KernelType::Program(b.ty().program_type())
                    && self.machine(Operand::Shared(a), b.operand_view())
            }
            (Shared(a), Native(crate::kernel::program_argument!(b)))
            | (Native(crate::kernel::program_argument!(b)), Shared(a))
                if a.ty() == &KernelType::Program(b.program_type()) =>
            {
                scalar(b).is_some_and(|word| {
                    self.machine_operands_at_boundary(
                        Operand::Shared(a),
                        word,
                        false,
                        [false, true],
                    )
                })
            }
            _ => false,
        }
    }

    fn mixed_algebraic(&mut self, shared: &KernelTerm, native: &AlgebraicTerm) -> bool {
        use crate::kernel::AlgebraicTermNode as T;
        crate::instrumentation::record_deterministic_work(1);
        if shared.ty() != &KernelType::Algebraic(native.algebraic_type.clone()) {
            return false;
        }
        match (shared.node(), &native.node) {
            (N::TypeValue(a), T::TypeValue(b)) => a == b,
            (N::Variable(a), T::Variable(b)) => a == b,
            (N::AlgebraicCall(_), T::PureFunctionApplication { .. })
            | (N::AlgebraicRead(_), T::MemoryLoad { .. }) => {
                // Mixed call admission already compares imported arguments as
                // common roots, including their exact shared identities. Keep
                // that policy at this selected adapter, not native Eq/Ord.
                self.common_algebraic(
                    shared,
                    &crate::kernel::KernelTermImport::default().algebraic(native),
                )
            }
            // Constructors, matches and conditionals are not admitted here.
            // Refusal must not import all their fields, arms or branches.
            _ => false,
        }
    }

    fn common_algebraic(&mut self, a: &KernelTerm, b: &KernelTerm) -> bool {
        if a.ty() != b.ty() {
            return false;
        }
        if matches!(
            (a.node(), b.node()),
            (N::AlgebraicCall(_), N::AlgebraicCall(_))
        ) && !self.seen.insert((a.id(), b.id()))
        {
            return true;
        }
        match (a.node(), b.node()) {
            (N::TypeValue(a), N::TypeValue(b)) => a == b,
            (N::Variable(a), N::Variable(b)) => a == b,
            (N::AlgebraicCall(a), N::AlgebraicCall(b)) => {
                a.name == b.name
                    && a.arguments.len() == b.arguments.len()
                    && a.arguments.iter().zip(&b.arguments).all(|(a, b)| {
                        self.call_argument(CallArgument::Shared(a), CallArgument::Shared(b))
                    })
            }
            (N::AlgebraicRead(a), N::AlgebraicRead(b)) => {
                let (am, ap) = a.parts();
                let (bm, bp) = b.parts();
                am.read_key() == bm.read_key() && self.shared_addresses(ap, bp)
            }
            _ => false,
        }
    }

    fn program_inputs(&mut self, a: &ProgramValue, b: &ProgramValue) -> bool {
        if a.program_type() != b.program_type() {
            return false;
        }
        match (scalar(a), scalar(b)) {
            (Some(a), Some(b)) => self.machine_operands_at_boundary(a, b, false, [true; 2]),
            _ => match (a, b) {
                (ProgramValue::Void, ProgramValue::Void) => true,
                (ProgramValue::Pointer(a), ProgramValue::Pointer(b)) => self.pointer_value(a, b),
                _ => false,
            },
        }
    }

    fn argument(&mut self, left: &A, right: &A) -> bool {
        match (left, right) {
            (
                A::SharedMachine(crate::kernel::MachineCallArgument(a)),
                A::SharedMachine(crate::kernel::MachineCallArgument(b)),
            ) => {
                // Written arguments still cross a certification boundary.
                // Sharing their producer does not certify an unsupported cast.
                a.ty() == b.ty()
                    && self.machine_operands_at_boundary(
                        a.operand_view(),
                        b.operand_view(),
                        false,
                        [true; 2],
                    )
            }
            (
                A::SharedMachine(crate::kernel::MachineCallArgument(a)),
                crate::kernel::program_argument!(b),
            )
            | (
                crate::kernel::program_argument!(b),
                A::SharedMachine(crate::kernel::MachineCallArgument(a)),
            ) => {
                a.ty().program_type() == b.program_type()
                    && scalar(b).is_some_and(|b| {
                        self.machine_operands_at_boundary(a.operand_view(), b, false, [false, true])
                    })
            }
            (crate::kernel::program_argument!(a), crate::kernel::program_argument!(b)) => {
                self.program_inputs(a, b)
            }
            (
                A::ArrayRef {
                    point: am,
                    pointer: ap,
                    element_type: at,
                },
                A::ArrayRef {
                    point: bm,
                    pointer: bp,
                    element_type: bt,
                },
            ) => {
                at == bt
                    && am.as_ref().map(ProgramPoint::read_key)
                        == bm.as_ref().map(ProgramPoint::read_key)
                    && self.program_inputs(ap, bp)
            }
            (A::Algebraic(a), A::Algebraic(b)) => self.algebraic(a, b),
            // Unsupported Integer payloads retain the existing alpha route;
            // written syntax is never collapsed to numeric observation keys.
            _ => false,
        }
    }
}

fn boolean_argument_byte(root: &KernelTerm) -> Option<crate::kernel::RetainedBool> {
    use crate::kernel::{BooleanOperandView, RetainedBool};
    if let Some(value) = BooleanOperandView::Shared(root).constant() {
        return Some(RetainedBool::literal(value));
    }
    if root.ty() == &KernelType::Program(ProgramType::Bool)
        && let N::Variable(variable) = root.node()
    {
        return Some(RetainedBool::byte_variable(*variable));
    }
    None
}

/// Read the selected machine producer of a stored argument. Opaque
/// projections cannot supply an integer spelling.
fn width_operand(view: Operand<'_>) -> Option<Operand<'_>> {
    let Operand::Shared(root) = view;
    if !matches!(root.node(), N::ObservedArgument(_) | N::CallArgument(_)) {
        return Some(view);
    }
    if let Some(source) = root.written_scalar_slot() {
        if source.is_pointer_integer() {
            return None;
        }
        MachineIntegerType::from_program_type(source.program_type())?;
        return Some(Operand::Shared(source.written_operand_root()?));
    }
    match root.written_argument()? {
        crate::kernel::program_argument!(value) => Some(value.written_integer_operand()?.1),
        A::SharedMachine(crate::kernel::MachineCallArgument(observation)) => {
            Some(observation.operand_view())
        }
        _ => None,
    }
}

fn has_stored_spelling(view: Operand<'_>) -> bool {
    let Operand::Shared(root) = view;
    matches!(
        root.node(),
        N::WrittenMachine(_) | N::MachineObservationInput { .. } | N::ImportedScalar(_)
    )
}

fn numeric_call(
    view: Operand<'_>,
    float_value: bool,
    width: bool,
) -> Option<(&str, CallArguments<'_>)> {
    match view {
        Operand::Shared(root) => match root.node() {
            node if width && let Some(call) = node.written_word_mixed_call() => {
                let (name, slots) = call.parts();
                Some((name, CallArguments::Stored(slots)))
            }
            N::FloatCall(call) if float_value => Some((
                &call.name,
                CallArguments::FloatValues(&call.arguments, &call.shared_machine_arguments),
            )),
            N::FloatCall(call) => Some((&call.name, CallArguments::Shared(&call.arguments))),
            N::Call { name, arguments }
                if matches!(root.ty(), KernelType::Program(ty)
                    if MachineIntegerType::from_program_type(*ty).is_some()) =>
            {
                Some((name, CallArguments::Shared(arguments)))
            }
            N::MachineObservationInput { observation, .. } => {
                let application = observation.captured_machine_application()?;
                Some((application.name(), CallArguments::Captured(application)))
            }
            _ => None,
        },
    }
}

fn numeric_conversion(view: Operand<'_>) -> Option<((ProgramType, ProgramType), Operand<'_>)> {
    {
        let Operand::Shared(root) = view;
        match root.node() {
            N::FloatConvert {
                source,
                destination,
                operand,
            } => {
                return Some(((*source, *destination), Operand::Shared(operand)));
            }
            // Only scalar arguments previously carried as value words admit
            // a written conversion at this boundary.
            N::ImportedScalar(input)
                if MachineIntegerType::from_program_type(input.carrier()).is_none() => {}
            _ => return None,
        }
    }
    let (name, arguments) = view.word_call()?;
    if arguments.len() != 1 {
        return None;
    }
    Some((
        crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)?,
        arguments.get(0)?,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTermExport, VerificationSession};
    use crate::kernel::{KernelTermImport, MachineCastSpelling, test_terms as roots};

    #[test]
    fn width_certification_selects_argument_roots_and_keeps_imported_casts_cold() {
        use MachineIntegerType::{Int32, UInt64};
        let _session = VerificationSession::enter();
        let held =
            KernelTerm::observed_written_argument_for_test(A::from(roots::int32_literal_value(9)));
        let opaque = KernelTerm::observed_written_argument_for_test(A::from(ProgramValue::Void));
        let literal = roots::int32_literal(9);
        let other = roots::int32_literal(10);
        let direct = KernelTerm::fixture_written_cast(Int32, UInt64, literal.clone());
        let cast = roots::written_slot(UInt64, direct.clone());
        let changed = roots::written_slot(
            UInt64,
            KernelTerm::fixture_written_cast(Int32, UInt64, other.clone()),
        );
        assert_ne!(cast, direct);
        let exports = KernelTermExport::machine_export_count();
        for (first, second, expected) in [
            (&held, &literal, true),
            (&held, &other, false),
            (&opaque, &literal, false),
            (&cast, &direct, true),
            (&cast, &changed, false),
        ] {
            for (a, b) in [(first, second), (second, first)] {
                assert_eq!(
                    Comparison::default().machine_operands(
                        Operand::Shared(a),
                        Operand::Shared(b),
                        true,
                    ),
                    expected
                );
            }
        }
        assert!(!cast.has_exported_machine_leaf());
        assert!(!changed.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn certifying_mixed_calls_borrows_the_selected_scalar_slots() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let call = |name: &str, value| {
            crate::kernel::test_terms::written_mixed_slots(
                format,
                name,
                [
                    crate::kernel::ApplicationSlot::scalar_fixture(roots::int32_literal_value(
                        value,
                    )),
                    crate::kernel::ApplicationSlot::scalar_fixture(roots::int32_literal_value(7)),
                ],
                DeclaredResultType::int32(),
            )
        };
        let first = call("attached", 5);
        let exports = KernelTermExport::machine_export_count();
        for (candidate, expected) in [
            (call("attached", 5), true),
            (call("changed", 5), false),
            (call("attached", 7), false),
        ] {
            for (a, b) in [(&first, &candidate), (&candidate, &first)] {
                assert_eq!(
                    Comparison::default().machine_operands(
                        Operand::Shared(a),
                        Operand::Shared(b),
                        true,
                    ),
                    expected
                );
                let call = a.node().written_word_mixed_call().unwrap();
                assert!(!call.has_native_output());
                assert!(call.parts().1.iter().all(|slot| matches!(
                    slot, crate::kernel::ApplicationSlot::Scalar { output, .. } if output.get().is_none()
                )));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn captured_uint64_certification_does_not_assemble_the_boxed_read() {
        use crate::kernel::{
            Address, ExecutionState, LoadKind, RetainedUInt64, WrittenMachineRead,
        };

        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_041_071));
        let at = point.clone().for_indexed_cell_read();
        let selected = WrittenMachineRead::named(at, Box::new(cell.clone()), LoadKind::Bits64);
        let exact =
            WrittenMachineRead::named(point.for_exact_read(), Box::new(cell), LoadKind::Bits64);
        let boxed = |read| {
            A::from(ProgramValue::UInt64(
                RetainedUInt64::from_read(read).unwrap(),
            ))
        };
        let application = crate::kernel::SharedPureApplication::intern_fixture(
            "certificate_boxed_word".into(),
            vec![boxed(selected)],
        );
        let slot = CallArguments::Captured(&application)
            .argument(0, false)
            .unwrap();
        let native = boxed(exact);
        assert!(!application.has_written_scalar_argument_output(0));
        let exports = KernelTermExport::machine_export_count();
        assert!(Comparison::default().call_argument(slot, CallArgument::Native(&native)));
        assert!(Comparison::default().width_call_argument(CallArgument::Native(&native), slot));
        let nonword = A::from(ProgramValue::Void);
        assert!(!Comparison::default().width_call_argument(slot, CallArgument::Native(&nonword)));
        assert!(!application.has_written_scalar_argument_output(0));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn boxed_registered_uint64_certification_keeps_the_written_comparison_policy() {
        use crate::kernel::{
            Address, ExecutionState, LoadKind, RetainedUInt64, WrittenMachineRead,
        };
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_041_041));
        let selected = point.clone().for_indexed_cell_read();
        let read =
            |point, address| WrittenMachineRead::named(point, Box::new(address), LoadKind::Bits64);
        let a = read(selected, cell.clone());
        let b = read(point.clone().for_exact_read(), cell);
        let other = read(
            point.for_exact_read(),
            Address::symbolic(Variable(1_041_042)),
        );
        let left = RetainedUInt64::from_read(a).unwrap();
        let exports = KernelTermExport::machine_export_count();
        for (read, expected) in [(b, true), (other, false)] {
            let right = RetainedUInt64::from_read(read).unwrap();
            let left_view = Operand::Shared(left.operand_root());
            let right_view = Operand::Shared(right.operand_root());
            assert_eq!(
                Comparison::default().machine(left_view, right_view),
                expected
            );
            for width in [false, true] {
                assert_eq!(
                    Comparison::default()
                        .machine_operands_at_boundary(left_view, right_view, width, [true; 2]),
                    expected
                );
                assert_eq!(
                    Comparison::default()
                        .machine_operands_at_boundary(right_view, left_view, width, [true; 2]),
                    expected
                );
            }
            assert!(matches!(
                right.operand_root().integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ));
        }
        assert!(matches!(
            left.operand_root().integer_read_form(),
            Some(crate::kernel::IntegerReadForm::Descriptor { .. })
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn imported_scalar_call_arguments_compare_through_borrowed_carriers() {
        let _session = VerificationSession::enter();
        let word = |bits| {
            A::from(crate::kernel::test_terms::bool_literal_value(
                crate::kernel::MachineIntegerType::UInt8,
                bits,
            ))
        };
        let native = word(2);
        let imported = crate::kernel::KernelTermImport::default().argument(&native);
        let same = crate::kernel::KernelTermImport::default().argument(&native);
        let different = word(3);
        let retained = CallArgument::Shared(&imported);
        let compare = |a, b| Comparison::default().call_argument(a, b);
        assert!(compare(retained, CallArgument::Shared(&same)));
        assert!(compare(CallArgument::Native(&native), retained));
        assert!(!compare(retained, CallArgument::Native(&different)));
        assert!(!imported.has_cached_native_argument());
        assert!(!same.has_cached_native_argument());
    }

    #[test]
    fn certification_borrows_complete_float_and_boolean_arguments_before_any_output() {
        use crate::kernel::KernelFloatType;
        let _session = VerificationSession::enter();
        fn compare(a: &KernelTerm, b: &KernelTerm) -> bool {
            Comparison::default().call_argument(CallArgument::Shared(a), CallArgument::Shared(b))
        }
        let before = KernelTermExport::machine_export_count();
        for ty in [
            ProgramType::Float32,
            ProgramType::Float64,
            ProgramType::Bool,
        ] {
            let make = |carrier, bits| {
                KernelTerm::owned_imported_scalar(
                    ty,
                    WrittenWordSlot::rewritten_argument(KernelTerm::written_machine_literal(
                        carrier, bits,
                    ))
                    .unwrap(),
                )
            };
            let a = make(MachineIntegerType::UInt32, 7);
            let b = make(MachineIntegerType::UInt32, 7);
            let c = make(MachineIntegerType::Int32, 7);
            let d = make(MachineIntegerType::UInt32, 8);
            assert!(compare(&a, &b));
            assert!(!compare(&a, &c));
            assert!(!compare(&a, &d));
            for term in [&a, &b, &c, &d] {
                let Some(WrittenWordSlot::Leaf(_, output)) = term.node().written_word_slot() else {
                    panic!("retained literal")
                };
                assert!(output.get().is_none());
            }
        }
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let opaque = |bits| {
                KernelTerm::opaque_float_call(
                    format,
                    "certificate_input".into(),
                    vec![WrittenWordSlot::rewritten_argument(roots::int32_literal(bits)).unwrap()],
                )
            };
            let a = opaque(42);
            let b = opaque(42);
            let c = opaque(43);
            assert!(compare(&a, &b));
            assert!(!compare(&a, &c));
            for term in [&a, &b, &c] {
                assert!(!term.node().written_call_has_native_output());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn shared_pointer_certification_preserves_complete_metadata_and_bounds_admission() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::{Address, IntegerTerm, ObjectTypeEvidence, Pointer, SubobjectBounds};
        let _session = VerificationSession::enter();
        let base = Pointer::new(
            Address::symbolic(Variable(999980)),
            ProgramType::Int32.ptr(),
        );
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let bounds = SubobjectBounds::constant(base.address().clone(), 4);
        let values = vec![
            base.clone(),
            base.clone().with_type(ProgramType::Void.ptr()),
            base.clone()
                .with_provenance(Address::symbolic(Variable(999979))),
            base.clone()
                .with_bounds_owner(Some(Address::symbolic(Variable(999978)))),
            base.clone().with_bounds(Some(bounds)),
            base.clone().with_bounds(Some(SubobjectBounds::new(
                base.address().clone(),
                &crate::kernel::test_terms::integer_to_machine(
                    MachineIntegerType::Int32,
                    IntegerTerm::Variable(Variable(999977)),
                ),
            ))),
            base.clone()
                .with_object_type_evidence(Some(ObjectTypeEvidence::parameter(
                    class.clone(),
                    3,
                    1,
                    false,
                ))),
            base.clone()
                .with_object_type_evidence(Some(ObjectTypeEvidence::parameter(class, 3, 2, false))),
            base.clone()
                .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Short))),
            base,
        ];
        let exports = KernelTermExport::machine_export_count();
        for (i, a) in values.iter().enumerate() {
            for (j, b) in values.iter().enumerate() {
                // The first and last are the same base. An Integer conversion
                // in the bounds at index 5 is refused even against itself.
                let expected = (i == j && i != 5) || matches!((i, j), (0, 9) | (9, 0));
                assert_eq!(
                    Comparison::default().pointer_value(a, b),
                    expected,
                    "{i} vs {j}"
                );
                let (ar, br) = (
                    KernelTerm::shared_pointer_value(a.shared().clone()),
                    KernelTerm::shared_pointer_value(b.shared().clone()),
                );
                let (an, bn) = (
                    A::from(ProgramValue::Pointer(a.clone())),
                    A::from(ProgramValue::Pointer(b.clone())),
                );
                for (a, b) in [
                    (CallArgument::Shared(&ar), CallArgument::Shared(&br)),
                    (CallArgument::Shared(&ar), CallArgument::Native(&bn)),
                    (CallArgument::Native(&an), CallArgument::Shared(&br)),
                ] {
                    assert_eq!(Comparison::default().call_argument(a, b), expected);
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // Shared bounds must not acquire the numeric identity shortcut.
        assert!(!Comparison::default().pointer_value(&values[5], &values[5]));
    }

    #[test]
    fn rewritten_widths_follow_the_written_certificate_admission() {
        use crate::kernel::MachineBinaryOp;
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(ProgramType::Int32);
        let var = KernelTerm::variable(ty.clone(), Variable(999974));
        let one = KernelTerm::int32_literal(1);
        let guard = KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::LessEqual,
            [var.clone(), one.clone()],
        );
        let yes = KernelTerm::machine_if_shared(format, [guard, var.clone(), one.clone()]);
        let no = KernelTerm::integer_to_machine(
            format,
            KernelTerm::variable(KernelType::Integer, Variable(999973)),
        )
        .unwrap();
        let wrap = |value| KernelTerm::fixture_call(ty.clone(), "width".into(), vec![value]);
        let trees = [
            var.clone(),
            one.clone(),
            yes.clone(),
            no.clone(),
            wrap(yes),
            wrap(no.clone()),
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [var, no]),
        ];
        // The conversion and both parents containing it are inadmissible.
        let admitted = [true, true, true, false, true, false, false];
        let exports = KernelTermExport::machine_export_count();
        for (i, a) in trees.iter().enumerate() {
            for (j, b) in trees.iter().enumerate() {
                for boxed in [[false, false], [true, false], [false, true], [true, true]] {
                    assert_eq!(
                        Comparison::default().machine_operands_at_boundary(
                            Operand::Shared(a),
                            Operand::Shared(b),
                            true,
                            boxed
                        ),
                        i == j && admitted[i],
                        "width pair {i}, {j} {boxed:?}"
                    );
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_captured_pointer_certification_preserves_memory_state() {
        use crate::kernel::{Address, Pointer, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let changed = memory.clone().store(
            Address::null(),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let pointer = Pointer::new(
            Address::symbolic(Variable(999976)),
            ProgramType::Int32.ptr(),
        );
        let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let shared = |memory: &SymbolicMemory| {
            KernelTerm::shared_array_reference(
                Some(crate::kernel::ProgramPoint::at(
                    &crate::kernel::intern_memory_ref(memory),
                )),
                root.clone(),
                ProgramType::Int32,
            )
            .unwrap()
        };
        let a = shared(&memory);
        for (memory, expected) in [(&memory, true), (&changed, false)] {
            let b = shared(memory);
            let native = A::ArrayRef {
                point: Some(crate::kernel::ProgramPoint::of_memory(memory)),
                pointer: ProgramValue::Pointer(pointer.clone()),
                element_type: ProgramType::Int32,
            };
            assert_eq!(
                Comparison::default()
                    .call_argument(CallArgument::Shared(&a), CallArgument::Shared(&b)),
                expected
            );
            assert_eq!(
                Comparison::default()
                    .call_argument(CallArgument::Shared(&a), CallArgument::Native(&native)),
                expected
            );
        }
    }

    #[test]
    fn certificate_reads_compare_the_selected_descriptor_without_caching_a_native_leaf() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory);
        let address = Address::symbolic(Variable(999971));
        let root = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            &address,
            LoadKind::Int32,
        )
        .unwrap();
        let changed = memory.clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        for (point, cell, kind, expected) in [
            (point.clone(), address.clone(), LoadKind::Int32, true),
            (
                ProgramPoint::starting_at(&changed),
                address.clone(),
                LoadKind::Int32,
                false,
            ),
            (
                point.clone(),
                Address::symbolic(Variable(999970)),
                LoadKind::Int32,
                false,
            ),
            (point.clone(), address.clone(), LoadKind::UInt32, false),
        ] {
            let candidate = roots::read_root(MachineIntegerType::Int32, point, cell, kind);
            for width in [false, true] {
                assert_eq!(
                    Comparison::default().machine_operands(
                        Operand::Shared(&root),
                        Operand::Shared(&candidate),
                        width
                    ),
                    expected
                );
            }
        }
        assert!(!root.has_cached_machine_leaf());
    }

    #[test]
    fn float_literal_certification_keeps_its_written_carrier_and_cold_cache() {
        use crate::kernel::KernelFloatType;
        let _session = VerificationSession::enter();
        let bits = 0x8000_0000;
        let root = KernelFloatType::Float32.written_literal(MachineIntegerType::Int32, bits);
        for (carrier, value, expected) in [
            (MachineIntegerType::Int32, bits, true),
            (MachineIntegerType::UInt32, bits, false),
            (MachineIntegerType::Int32, 0, false),
        ] {
            let candidate = KernelTerm::written_machine_literal(carrier, value);
            assert_eq!(
                Comparison::default().machine_operands_at_boundary(
                    Operand::Shared(&root),
                    Operand::Shared(&candidate),
                    false,
                    [false, true]
                ),
                expected
            );
        }
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn condition_certification_reads_the_selected_operands_without_exporting_the_guard() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let cell = Address::symbolic(Variable(999_762));
        let other_cell = Address::symbolic(Variable(999_763));
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let other_point = ProgramPoint::starting_at(&memory).for_exact_read();
        assert_ne!(point.read_version_id(), other_point.read_version_id());
        let format = MachineIntegerType::Int32;
        let guard = |word| {
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [word, KernelTerm::int32_literal(3)],
            ))
            .unwrap()
        };
        let selected = KernelTerm::shared_scalar_read_descriptor(
            format,
            &point,
            cell.shared(),
            LoadKind::Int32,
        );
        let expected = guard(selected.clone());
        let written = |point: &ProgramPoint, addr: &Address, kind| {
            roots::read_root(format, point.clone(), addr.clone(), kind)
        };
        let reference = written(&point, &cell, LoadKind::Int32);
        for (p, addr, kind, same) in [
            (&point, &cell, LoadKind::Int32, true),
            (&other_point, &cell, LoadKind::Int32, false),
            (&point, &other_cell, LoadKind::Int32, false),
            (&point, &cell, LoadKind::UInt32, false),
        ] {
            let input = written(p, addr, kind);
            assert_eq!(
                Comparison::default().machine(Operand::Shared(&reference), Operand::Shared(&input)),
                same
            );
            let candidate = guard(input);
            assert_eq!(conditions_equal(&expected, &candidate), same);
            assert!(!expected.root().unwrap().has_cached_machine_leaf());
            assert!(!candidate.root().unwrap().has_cached_machine_leaf());
            assert!(!selected.has_cached_machine_leaf());
        }
    }

    #[test]
    fn compound_width_call_checks_float_read_slots_before_export() {
        use crate::kernel::{KernelFloatType, ProgramPoint, SymbolicMemory};

        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let later = ProgramPoint::starting_at(&memory).for_exact_read();
        let cell = Address::symbolic(Variable(999_775));
        let other = Address::symbolic(Variable(999_776));
        let format = MachineIntegerType::Int32;
        let guard = |slot| {
            let word = KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32),
                "measured_width".into(),
                vec![slot],
            );
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessEqual,
                [word, KernelTerm::int32_literal(8)],
            ))
            .unwrap()
        };
        let integer = KernelTerm::variable(KernelType::Integer, Variable(999_777));
        let before = KernelTermExport::float_export_count();
        for (ty, other_ty) in [
            (KernelFloatType::Float32, KernelFloatType::Float64),
            (KernelFloatType::Float64, KernelFloatType::Float32),
        ] {
            let read = |ty, point: &ProgramPoint, cell: &Address| {
                KernelTerm::float_read(ty, point.clone(), cell.shared().clone())
            };
            let selected = read(ty, &first, &cell);
            let goal = guard(selected.clone());
            assert!(conditions_equal(&goal, &goal));
            for wrong in [
                read(ty, &later, &cell),
                read(ty, &first, &other),
                read(other_ty, &first, &cell),
                integer.clone(),
            ] {
                let wrong = guard(wrong);
                assert!(!conditions_equal(&goal, &wrong));
                assert!(!conditions_equal(&wrong, &goal));
            }
            assert!(!selected.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::float_export_count(), before);
    }

    #[test]
    fn compound_width_call_keeps_the_written_float_literal_cold() {
        use crate::kernel::KernelFloatType;

        let _session = VerificationSession::enter();
        for (format, carrier, other_carrier, bits) in [
            (
                KernelFloatType::Float32,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                0x8000_0000,
            ),
            (
                KernelFloatType::Float64,
                MachineIntegerType::UInt64,
                MachineIntegerType::Int64,
                0x8000_0000_0000_0000,
            ),
        ] {
            let root = format.written_literal(carrier, bits);
            let native =
                |carrier, bits| A::from(format.retain(format.written_literal(carrier, bits)));
            let written = native(carrier, bits);
            let compare = |value: &A, expected| {
                let retained = CallArgument::Shared(&root);
                let old = CallArgument::Native(value);
                assert_eq!(Comparison::default().argument(&written, value), expected);
                assert_eq!(
                    Comparison::default().width_call_argument(retained, old),
                    expected
                );
                assert_eq!(
                    Comparison::default().width_call_argument(old, retained),
                    expected
                );
            };
            let exports = KernelTermExport::float_export_count();
            compare(&written, true);
            compare(&native(other_carrier, bits), false);
            compare(&native(carrier, 0), false);
            assert!(!root.has_cached_native_argument());
            assert_eq!(exports, KernelTermExport::float_export_count());
        }
    }

    #[test]
    fn compound_comparison_replay_checks_operand_order_and_refuses_unadmitted_children() {
        use crate::kernel::{Address, KernelMemoryRead, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let cell = Address::symbolic(Variable(999765));
        let memory = SymbolicMemory::new();
        let index =
            |point| KernelMemoryRead::at(point, &cell).scalar_operand(format, LoadKind::Int32);
        let read = index(ProgramPoint::starting_at(&memory).for_exact_read());
        let other = index(ProgramPoint::starting_at(&memory).for_exact_read());
        let var = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999766));
        let sum = |left, right| {
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [left, right])
        };
        let guard = |word| {
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessEqual,
                [word, KernelTerm::int32_literal(8)],
            ))
            .unwrap()
        };
        let original = guard(sum(read.clone(), var.clone()));
        let unsupported = KernelTerm::integer_to_machine(
            format,
            KernelTerm::variable(KernelType::Integer, Variable(999767)),
        )
        .unwrap();
        let refused = guard(sum(read.clone(), unsupported));
        let count = KernelTermExport::machine_export_count();
        assert!(conditions_equal(&original, &original));
        assert!(!conditions_equal(
            &original,
            &guard(sum(other.clone(), var.clone()))
        ));
        assert!(!conditions_equal(&original, &guard(sum(var, read.clone()))));
        assert!(!conditions_equal(&refused, &refused));
        assert_eq!(KernelTermExport::machine_export_count(), count);
        assert!(!original.root().unwrap().has_cached_machine_leaf());
        assert!(!refused.root().unwrap().has_cached_machine_leaf());
        assert!(!read.has_cached_native_argument());
        assert!(!other.has_cached_native_argument());
    }

    #[test]
    fn float_read_certification_keeps_the_selected_point_and_cold_native_cache() {
        use crate::kernel::{Address, KernelFloatType, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let cell = Address::symbolic(Variable(999969));
        let read = KernelTerm::float_read(
            KernelFloatType::Float32,
            point.clone(),
            cell.shared().clone(),
        );
        for (address, kind, expected) in [
            (cell.clone(), LoadKind::Float32, true),
            (cell.clone(), LoadKind::Float64, false),
            (Address::null(), LoadKind::Float32, false),
        ] {
            let candidate = KernelTerm::float_read(
                if kind == LoadKind::Float32 {
                    KernelFloatType::Float32
                } else {
                    KernelFloatType::Float64
                },
                point.clone(),
                address.shared().clone(),
            );
            assert_eq!(
                Comparison::default().machine_operands_at_boundary(
                    Operand::Shared(&read),
                    Operand::Shared(&candidate),
                    false,
                    [false, true]
                ),
                expected
            );
        }
        assert!(!read.has_cached_native_argument());
    }

    #[test]
    fn float_read_certification_distinguishes_selected_points_at_both_widths() {
        use crate::kernel::{
            Address, KernelFloatType, KernelTermNode, LoadKind, ProgramPoint, SymbolicMemory,
        };

        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let second = ProgramPoint::starting_at(&memory).for_exact_read();
        assert_ne!(first.read_version_id(), second.read_version_id());
        let cell = Address::symbolic(Variable(999970));
        for (format, wrong_kind) in [
            (KernelFloatType::Float32, LoadKind::Float64),
            (KernelFloatType::Float64, LoadKind::Float32),
        ] {
            for (selected, other) in [(&first, &second), (&second, &first)] {
                let read = KernelTerm::float_read(format, selected.clone(), cell.shared().clone());
                let KernelTermNode::FloatRead(descriptor) = read.node() else {
                    panic!("a retained floating read");
                };
                assert_eq!(
                    descriptor.parts().0.read_version_id(),
                    selected.read_version_id()
                );
                let kind = format.load_kind();
                let mismatched = crate::kernel::test_terms::float_read_with_kind(
                    format, selected, &cell, wrong_kind,
                );
                let N::ImportedScalar(input) = mismatched.node() else {
                    panic!("supplied read");
                };
                for (other, expected) in [(&read, false), (&mismatched, true)] {
                    assert_eq!(
                        Comparison::default().machine_operands_at_boundary(
                            Operand::Shared(&mismatched),
                            Operand::Shared(other),
                            false,
                            [true, true]
                        ),
                        expected
                    );
                }
                assert!(!input.has_cached_exact_read_argument());
                assert!(!mismatched.has_exported_machine_leaf());
                for (at, address, written_kind, expected) in [
                    (selected, cell.clone(), kind, true),
                    (other, cell.clone(), kind, false),
                    (selected, cell.clone(), wrong_kind, false),
                    (selected, Address::null(), kind, false),
                ] {
                    let candidate = KernelTerm::float_read(
                        if written_kind == LoadKind::Float32 {
                            KernelFloatType::Float32
                        } else {
                            KernelFloatType::Float64
                        },
                        at.clone(),
                        address.shared().clone(),
                    );
                    assert_eq!(
                        Comparison::default().machine_operands_at_boundary(
                            Operand::Shared(&read),
                            Operand::Shared(&candidate),
                            false,
                            [false, true]
                        ),
                        expected,
                        "{format:?} at {at:?} as {written_kind:?}",
                    );
                }
                assert!(!read.has_cached_native_argument());
                assert!(!read.has_cached_machine_leaf());
            }
        }
    }

    #[test]
    fn shared_algebraic_read_certification_preserves_address_and_state_identity() {
        use crate::kernel::{Address, AlgebraicTermNode, AlgebraicType, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = crate::kernel::intern_memory_ref(&SymbolicMemory::new());
        let changed = crate::kernel::intern_memory_ref(&memory.memory().clone().store(
            Address::null(),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let pointer = Address::symbolic(Variable(999974));
        let other = Address::symbolic(Variable(999973));
        let ty = AlgebraicType::parameter("T".into());
        let root = KernelTerm::algebraic_read(
            ty.clone(),
            crate::kernel::ProgramPoint::at(&memory),
            pointer.shared().clone(),
        );
        for (state, address, expected) in [
            (&memory, &pointer, true),
            (&changed, &pointer, false),
            (&memory, &other, false),
        ] {
            let right = KernelTerm::algebraic_read(
                ty.clone(),
                crate::kernel::ProgramPoint::at(state),
                address.shared().clone(),
            );
            let native = AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::MemoryLoad {
                    point: crate::kernel::ProgramPoint::at(&state.clone()),
                    pointer: Box::new(address.clone()),
                },
            };
            assert_eq!(
                Comparison::default().common_algebraic(&root, &right),
                expected
            );
            assert_eq!(
                Comparison::default().mixed_algebraic(&root, &native),
                expected
            );
        }
    }

    #[test]
    fn shared_pointer_opaque_indices_keep_the_native_refusal() {
        use crate::kernel::{
            Address, IntegerTerm, KernelAddressOffset, Pointer, SharedAddress, SharedPointer,
        };
        let _session = VerificationSession::enter();
        let width = MachineIntegerType::Int32;
        let opaque = roots::integer_to_machine(width, IntegerTerm::Variable(Variable(999975)));
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            width,
            MachineIntegerType::UInt32,
            opaque.clone(),
        );
        let base = Pointer::new(Address::null(), ProgramType::Int32.ptr()).into_shared();
        for (child, expected) in [
            (opaque, false),
            (cast, false),
            (roots::int32_literal(7), true),
        ] {
            let index = roots::written_word_call(width, "opaque_index", [child]);
            assert!(matches!(index.node(), N::WrittenMachine(_)));
            let exports = KernelTermExport::machine_export_count();
            let mut value = base.node().clone();
            value.address = SharedAddress::new(
                value.address.block(),
                KernelAddressOffset::Int32Scaled {
                    value: index.clone(),
                    byte_width: 4,
                }
                .into_shared()
                .unwrap(),
            );
            value.provenance = value.address.clone();
            let root = KernelTerm::shared_pointer_value(SharedPointer::new(value));
            assert_eq!(
                Comparison::default()
                    .call_argument(CallArgument::Shared(&root), CallArgument::Shared(&root)),
                expected
            );
            assert!(!index.node().written_call_has_native_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn boolean_argument_certification_keeps_literal_raw_word_and_logical_admission() {
        let _session = VerificationSession::enter();
        let mut cases = Vec::new();
        for condition in [
            crate::kernel::StoredConditionTerm::constant(false),
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [
                    crate::kernel::MachineOperandView::Shared(&roots::int32_variable(999983)),
                    crate::kernel::MachineOperandView::Shared(&roots::int32_literal(4)),
                ],
            ),
        ] {
            let root = condition.kernel_operand();
            let native = A::from(ProgramValue::of_stored_bool(condition));
            cases.push((root, native));
        }
        let binder = crate::kernel::StoredConditionTerm::variable(Variable(999983));
        cases.push((
            binder.kernel_operand(),
            A::from(ProgramValue::of_stored_bool(binder)),
        ));
        let conditional = crate::kernel::StoredConditionTerm::boolean_if_raw(
            crate::kernel::StoredConditionTerm::variable(Variable(999983)),
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::constant(false),
        );
        cases.push((
            conditional.kernel_operand(),
            A::from(ProgramValue::of_stored_bool(conditional)),
        ));
        cases.push((
            KernelTerm::variable(KernelType::Program(ProgramType::Bool), Variable(999983)),
            A::from(ProgramValue::Bool(
                crate::kernel::RetainedBool::byte_variable(Variable(999983)),
            )),
        ));
        let raw = A::from(crate::kernel::test_terms::bool_literal_value(
            crate::kernel::MachineIntegerType::UInt8,
            2,
        ));
        cases.push((
            crate::kernel::KernelTermImport::default().argument(&raw),
            raw,
        ));
        let admitted = [true, true, false, false, false, true, true];
        assert_eq!(cases.len(), admitted.len());
        // Distinguish false, true, a byte variable and the noncanonical byte 2.
        let exports = KernelTermExport::machine_export_count();
        let bytes = cases
            .iter()
            .zip(admitted)
            .filter_map(|(pair, allowed)| allowed.then_some(pair));
        for (left, _) in bytes.clone() {
            for (right, native) in bytes.clone() {
                for other in [CallArgument::Shared(right), CallArgument::Native(native)] {
                    assert_eq!(
                        Comparison::default().call_argument(CallArgument::Shared(left), other),
                        left == right
                    );
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for ((root, native), expected) in cases.into_iter().zip(admitted) {
            assert_eq!(Comparison::default().argument(&native, &native), expected);
            let exports = KernelTermExport::machine_export_count();
            for (left, right) in [
                (CallArgument::Shared(&root), CallArgument::Native(&native)),
                (CallArgument::Native(&native), CallArgument::Shared(&root)),
                (CallArgument::Shared(&root), CallArgument::Shared(&root)),
            ] {
                assert_eq!(Comparison::default().call_argument(left, right), expected);
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let crate::kernel::program_argument!(ProgramValue::Bool(byte)) = native else {
                panic!("Boolean argument");
            };
            assert!(!byte.operand_root().has_exported_machine_leaf());
        }
    }

    #[test]
    fn mixed_algebraic_call_certification_preserves_imported_argument_identity() {
        use crate::kernel::{AlgebraicTermNode, AlgebraicType, IntegerTerm};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let call = |argument| AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("T".into()),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "identity_boundary".into(),
                arguments: vec![argument],
            },
        };
        let converted = roots::integer_to_machine(format, IntegerTerm::Variable(Variable(999982)));
        let program = call(A::from(roots::int32_value(converted.clone())));
        let typed = call(A::from(roots::shared_machine(format, converted)));
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        // A written argument must be admitted even when both calls reference
        // the same root. The mixed comparison uses the imported identity.
        for left in [&program, &typed] {
            let shared = crate::kernel::KernelTermImport::default().algebraic(left);
            for right in [&program, &typed] {
                assert!(!algebraic_equal(left, right));
                assert!(Comparison::default().mixed_algebraic(&shared, right));
            }
        }

        let literal = |bits| {
            call(A::from(roots::shared_machine(
                format,
                roots::int32_literal(bits),
            )))
        };
        assert!(algebraic_equal(&literal(7), &literal(7)));
        assert!(!algebraic_equal(&literal(7), &literal(8)));
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn retained_numeric_calls_keep_native_admission_without_argument_exports() {
        let _session = VerificationSession::enter();
        use crate::kernel::KernelFloatType::{Float32, Float64};
        let variable = Variable(999984);
        let input = |ty: crate::kernel::KernelFloatType| {
            KernelTerm::variable(KernelType::Program(ty.program_type()), variable)
        };
        let format = MachineIntegerType::Int32;
        let call = |argument| {
            let application = SharedPureApplication::intern_carried(
                "numeric_boundary".into(),
                vec![A::from(argument)],
                crate::kernel::DeclaredResultType::int32(),
            );
            KernelTermImport::click_call_root(format, &application)
        };
        let check = |root: KernelTerm, other: KernelTerm, expected| {
            assert!(matches!(root.node(), N::Call { .. }));
            let application = root.captured_machine_application().unwrap();
            assert!(!application.has_written_scalar_argument_output(0));
            assert_ne!(root, other);
            let exports = KernelTermExport::float_export_count();
            for (left, right) in [(&root, &other), (&other, &root)] {
                assert_eq!(
                    Comparison::default().machine(Operand::Shared(left), Operand::Shared(right)),
                    expected
                );
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!application.has_written_scalar_argument_output(0));
        };
        for ty in [Float32, Float64] {
            let root = call(ty.retain(input(ty)));
            let observation = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            let other = KernelTerm::machine_observation_leaf(format, observation);
            let original = root.captured_machine_application().unwrap();
            let exports = KernelTermExport::float_export_count();
            let rebuilt = KernelTermImport::for_exact_field_inputs().machine_call(format, original);
            assert_eq!(rebuilt, root);
            for (left, right) in [(&root, &other), (&other, &root)] {
                assert!(Comparison::default().machine_operands(
                    Operand::Shared(left),
                    Operand::Shared(right),
                    true
                ));
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
            check(root, other, true);
        }
        // Keep the negation as arithmetic on both sides. Distinct variable
        // producers prevent an identity shortcut without exporting the argument.
        let observed = KernelTerm::observed_written_argument_for_test(A::from(
            crate::kernel::float32(variable),
        ));
        let negate = |value| KernelTerm::float_negate(Float32, value).unwrap();
        check(
            call(Float32.retain(negate(input(Float32)))),
            KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32),
                "numeric_boundary".into(),
                vec![negate(observed)],
            ),
            false,
        );
    }

    #[test]
    fn mixed_observation_certification_keeps_its_native_call_cold() {
        use crate::kernel::{IntegerTerm, SharedIntegerTerm, SharedMachineIntegerTerm};

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let make_call = |first, arity| {
            let application = SharedPureApplication::slot_fixture(
                "observed_certification".into(),
                &std::iter::once(crate::kernel::ApplicationSlot::scalar_fixture(
                    crate::kernel::test_terms::int32_literal_value(first),
                ))
                .chain((1..arity).map(|_| {
                    crate::kernel::ApplicationSlot::new(A::Integer(
                        IntegerTerm::constant_i64(7).into(),
                    ))
                }))
                .collect::<Vec<_>>(),
            );
            KernelTermImport::click_call_root(format, &application)
        };
        let mut costs = Vec::new();
        for arity in [2, 32, 256] {
            let source = make_call(17, arity);
            let other = KernelTerm::machine_observation_leaf(
                format,
                SharedMachineIntegerTerm::from_shared(format, make_call(19, arity)).unwrap(),
            );
            let observation =
                SharedMachineIntegerTerm::from_shared(format, source.clone()).unwrap();
            let application = observation.captured_machine_application().unwrap().clone();
            let captured = KernelTerm::machine_observation_leaf(format, observation.clone());
            let integer: SharedIntegerTerm = IntegerTerm::Machine(observation).into();
            let root = &integer.root().children()[0];
            assert_ne!(root, &captured);
            let observed = Operand::Shared(root);
            for width in [false, true] {
                for (left, right) in [
                    (observed, Operand::Shared(&other)),
                    (Operand::Shared(&other), observed),
                ] {
                    let (admitted, work) =
                        crate::instrumentation::measure_deterministic_work(|| {
                            Comparison::default().machine_operands(left, right, width)
                        });
                    assert!(!admitted);
                    costs.push(work);
                }
                // The Integer slots are unsupported even for equal calls.
                assert!(!Comparison::default().machine_operands_at_boundary(
                    observed,
                    Operand::Shared(&captured),
                    width,
                    [false, true]
                ));
            }
            assert!(!application.has_written_scalar_argument_output(0));
            assert!(!application.has_native_call_output());
        }
        assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
    }

    #[test]
    fn mixed_observation_certification_borrows_the_selected_match() {
        use crate::kernel::{
            AlgebraicValueType, BindingNames, IntegerTerm, KernelMatch, KernelMatchArm,
            KernelTermImport, SharedIntegerTerm,
        };

        let _session = VerificationSession::enter();
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
                format.program_type(),
            )]);
            let scrutinee = KernelTermImport::for_exact_field_inputs().algebraic(&scrutinee);
            let call = |binding| {
                let declaration = crate::kernel::test_terms::machine_variable(format, binding);
                let arm = KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![declaration.clone()],
                    binding_names: BindingNames::written(&["field".into()]),
                };
                let matched = KernelMatch::fixture(
                    declaration.ty().clone(),
                    scrutinee.clone(),
                    vec![(arm, declaration)],
                )
                .expect("well-typed match")
                .into_term();
                let application = SharedPureApplication::slot_fixture(
                    "certify_match_slot".into(),
                    &[
                        crate::kernel::ApplicationSlot::scalar_fixture(
                            crate::kernel::wrap_machine_root(format, &matched)
                                .expect("machine match"),
                        ),
                        crate::kernel::ApplicationSlot::new(A::from(ProgramValue::bool_constant(
                            true,
                        ))),
                    ],
                );
                KernelTermImport::click_call_root(MachineIntegerType::Int32, &application)
            };
            let written = call(Variable(999_985));
            let changed = call(Variable(999_986));
            let stored =
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, written.clone())
                    .unwrap();
            let application = stored.captured_machine_application().unwrap().clone();
            assert!(application.retained_match_argument(0).is_some());
            let captured =
                KernelTerm::machine_observation_leaf(MachineIntegerType::Int32, stored.clone());
            let other = KernelTerm::machine_observation_leaf(
                MachineIntegerType::Int32,
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, changed).unwrap(),
            );
            let observation: SharedIntegerTerm = IntegerTerm::Machine(stored).into();
            let retained = Operand::Shared(&observation.root().children()[0]);
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            for width in [false, true] {
                for (call, expected) in [(&captured, true), (&other, false)] {
                    let candidate = Operand::Shared(call);
                    assert_eq!(
                        Comparison::default().machine_operands_at_boundary(
                            Operand::Shared(&captured),
                            candidate,
                            width,
                            [true, true]
                        ),
                        expected,
                    );
                    assert_eq!(
                        Comparison::default().machine_operands_at_boundary(
                            retained,
                            candidate,
                            width,
                            [false, true]
                        ),
                        expected,
                    );
                    assert_eq!(
                        Comparison::default().machine_operands_at_boundary(
                            candidate,
                            retained,
                            width,
                            [true, false]
                        ),
                        expected,
                    );
                }
            }
            assert!(!application.has_native_call_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        }
    }

    #[test]
    fn retained_float_conversions_keep_native_certification_admission() {
        let _session = VerificationSession::enter();
        use crate::kernel::KernelFloatType::{Float32, Float64};
        let var = |ty: crate::kernel::KernelFloatType| {
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(999985))
        };
        let convert = |source| {
            KernelTerm::numeric_float_convert(ProgramType::Int32, Float32.program_type(), source)
                .unwrap()
        };
        let observed = |ty: crate::kernel::KernelFloatType| {
            KernelTerm::observed_written_argument_for_test(A::from(ty.retain(var(ty))))
        };
        let narrow =
            |value| KernelTerm::float_convert(Float32, Float64.program_type(), value).unwrap();
        let negate = |value| KernelTerm::float_negate(Float32, value).unwrap();
        for (a, b, expected) in [
            (var(Float32), var(Float32), true),
            (narrow(var(Float64)), narrow(var(Float64)), true),
            (negate(var(Float32)), negate(observed(Float32)), false),
        ] {
            let [left, right] = [a, b].map(convert);
            if !expected {
                assert_ne!(left, right);
            }
            let exports = KernelTermExport::machine_export_count();
            for (x, y, boxed) in [
                (&left, &right, [false, true]),
                (&right, &left, [true, false]),
            ] {
                assert_eq!(
                    Comparison::default().machine_operands_at_boundary(
                        Operand::Shared(x),
                        Operand::Shared(y),
                        false,
                        boxed
                    ),
                    expected
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    fn retained_leaf(value: u32) -> KernelTerm {
        roots::written_mixed_call(
            MachineIntegerType::UInt64,
            "strict_leaf",
            vec![A::from(roots::int32_literal_value(value))],
            crate::kernel::DeclaredResultType::int32(),
        )
    }
    fn condition(argument: KernelTerm) -> StoredConditionTerm {
        condition_with_operator(
            argument,
            MachineIntegerType::UInt8,
            CompareRelation::LessEqual,
        )
    }

    fn condition_with_operator(
        argument: KernelTerm,
        format: MachineIntegerType,
        relation: CompareRelation,
    ) -> StoredConditionTerm {
        let left = roots::machine_literal(MachineIntegerType::UInt8, 48);
        let right = roots::written_mixed_call(
            format,
            "strict_digit",
            vec![A::from(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, argument)
                    .unwrap(),
            )],
            crate::kernel::DeclaredResultType::int32(),
        );
        StoredConditionTerm::written_machine_comparison(
            format,
            relation,
            [roots::view(&left), roots::view(&right)],
        )
    }

    fn algebraic_call(argument: AlgebraicTerm, name: &str) -> AlgebraicTerm {
        let application = crate::kernel::SharedPureApplication::intern_fixture(
            "retained_length".into(),
            vec![A::algebraic(argument.clone())],
        );
        let root = crate::kernel::KernelTermImport::default()
            .machine_call(MachineIntegerType::UInt64, &application);
        AlgebraicTerm {
            algebraic_type: argument.algebraic_type.clone(),
            node: crate::kernel::AlgebraicTermNode::PureFunctionApplication {
                name: name.into(),
                arguments: vec![
                    A::algebraic(argument),
                    A::from(
                        SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, root)
                            .unwrap(),
                    ),
                ],
            },
        }
    }

    #[test]
    fn algebraic_call_certification_ignores_allocation_but_keeps_written_inputs() {
        use crate::kernel::{Address, AlgebraicTermNode, AlgebraicType, SymbolicMemory, Variable};
        let _session = VerificationSession::enter();
        let ty = AlgebraicType::parameter("T".into());
        let variable = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(995950)),
        };
        let left = algebraic_call(variable.clone(), "wrap");
        let right = algebraic_call(variable.clone(), "wrap");
        // Structural argument imports now reuse the same call root; no fresh
        // generic argument wrapper separates these identical producers.
        assert_eq!(left, right);
        let claim = |value: AlgebraicTerm| {
            Proposition::Equal(
                Term::Algebraic(value.into()),
                Term::Algebraic(variable.clone().into()),
            )
        };
        let exports = KernelTermExport::machine_export_count();
        assert!(algebraic_equal(&left, &right));
        assert!(propositions_alpha_equivalent(
            &claim(left.clone()),
            &claim(right)
        ));
        assert!(!algebraic_equal(
            &left,
            &algebraic_call(variable.clone(), "other")
        ));
        let changed = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(995951)),
        };
        assert!(!algebraic_equal(&left, &algebraic_call(changed, "wrap")));
        let memory = SymbolicMemory::new();
        let other = memory
            .clone()
            .store(Address::null(), roots::int32_literal_value(1));
        let read = |memory: &SymbolicMemory| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::MemoryLoad {
                point: crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory_ref(memory)),
                pointer: Box::new(Address::null()),
            },
        };
        assert!(!algebraic_equal(
            &algebraic_call(read(&memory), "wrap"),
            &algebraic_call(read(&other), "wrap")
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn fresh_retained_payloads_have_one_written_certification_syntax() {
        let _session = VerificationSession::enter();
        let left = condition(retained_leaf(7));
        let right = condition(retained_leaf(7));
        // Two fresh copies of one retained payload are one written leaf: its
        // identity comes from its content, not from a per-copy counter.
        assert_eq!(left, right);
        let exports = KernelTermExport::machine_export_count();
        assert!(conditions_equal(&left, &right));
        let left = Proposition::condition_is(left, true);
        let right = Proposition::condition_is(right, true);
        assert!(propositions_alpha_equivalent(&left, &right));
        let lines = crate::kernel::fact_stability::capture(|| {
            crate::kernel::fact_stability::compare(
                "retained syntax",
                &left,
                &crate::kernel::fact_stability::FactFree::Term(right),
            );
        });
        assert!(lines.is_empty(), "{lines:?}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    #[test]
    fn retained_syntax_rejects_changed_payload_operator_and_written_format() {
        let _session = VerificationSession::enter();
        assert!(!conditions_equal(
            &condition(retained_leaf(7)),
            &condition(retained_leaf(8))
        ));
        let binary = |operator| {
            KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                operator,
                [retained_leaf(7), retained_leaf(9)],
            )
        };
        assert!(!conditions_equal(
            &condition(binary(MachineBinaryOp::Add)),
            &condition(binary(MachineBinaryOp::Subtract))
        ));
        let left = condition(retained_leaf(7));
        for (format, relation) in [
            (MachineIntegerType::Int8, CompareRelation::LessEqual),
            (MachineIntegerType::UInt8, CompareRelation::LessThan),
        ] {
            let right = condition_with_operator(retained_leaf(7), format, relation);
            assert!(!conditions_equal(&left, &right));
        }
    }
    #[test]
    fn retained_syntax_keeps_states_and_pointer_qualifiers_exact() {
        let _session = VerificationSession::enter();
        let memory = crate::kernel::SymbolicMemory::new();
        let changed = memory.clone().store(
            crate::kernel::Address::null(),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let read = |memory: &crate::kernel::SymbolicMemory| {
            roots::read_root(
                MachineIntegerType::Int32,
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                Box::new(crate::kernel::Address::null()),
                crate::kernel::LoadKind::Int32,
            )
        };
        assert!(!Comparison::default().machine(
            Operand::Shared(&read(&memory)),
            Operand::Shared(&read(&changed))
        ));
        let pointer = crate::kernel::Pointer::new(
            crate::kernel::Address::null(),
            crate::kernel::ProgramType::Int32.ptr(),
        );
        let qualified = pointer.clone().with_declared_object_class(Some(
            crate::kernel::effective_type::CAccessClass::Scalar(
                crate::kernel::effective_type::CScalarClass::Int,
            ),
        ));
        assert!(!Comparison::default().argument(
            &A::from(ProgramValue::Pointer(pointer)),
            &A::from(ProgramValue::Pointer(qualified))
        ));
    }
    #[test]
    fn retained_syntax_preserves_argument_order_and_cast_spelling() {
        let _session = VerificationSession::enter();
        let call = |a, b| {
            roots::click_call(
                "ordered_call",
                vec![a, b],
                crate::kernel::DeclaredResultType::int32(),
            )
        };
        let argument = |value| {
            A::from(
                SharedMachineIntegerTerm::from_shared(
                    MachineIntegerType::UInt64,
                    retained_leaf(value),
                )
                .unwrap(),
            )
        };
        let left = call(argument(7), argument(9));
        let right = call(argument(9), argument(7));
        assert!(!Comparison::default().machine(Operand::Shared(&left), Operand::Shared(&right)));
        let cast = |encoding, source, destination| {
            KernelTerm::machine_cast_shared(
                encoding,
                source,
                destination,
                roots::machine_variable(source, Variable(711)),
            )
        };
        let generic = cast(
            MachineCastSpelling::Generic,
            MachineIntegerType::UInt32,
            MachineIntegerType::UInt64,
        );
        let legacy = cast(
            MachineCastSpelling::UInt64From32,
            MachineIntegerType::UInt32,
            MachineIntegerType::UInt64,
        );
        let source = cast(
            MachineCastSpelling::Generic,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
        );
        let destination = cast(
            MachineCastSpelling::Generic,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        );
        for different in [&legacy, &source, &destination] {
            assert!(
                !Comparison::default()
                    .machine(Operand::Shared(&generic), Operand::Shared(different))
            );
        }
        assert!(
            Comparison::default().machine(Operand::Shared(&generic), Operand::Shared(&generic))
        );
    }

    #[test]
    fn conditional_certificate_checks_each_branch_and_guard_producer() {
        use crate::kernel::{KernelTermExport, KernelType, Variable, VerificationSession};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = |id| KernelTerm::variable(KernelType::Bool, Variable(id));
        let choice = |guard, yes, no| {
            KernelTerm::machine_if_shared(
                format,
                [
                    guard,
                    KernelTerm::int32_literal(yes),
                    KernelTerm::int32_literal(no),
                ],
            )
        };
        let first = choice(variable(998709), 7, 9);
        let exports = KernelTermExport::machine_export_count();
        for (guard, yes, no) in [(998710, 7, 9), (998709, 8, 9), (998709, 7, 8)] {
            let changed = choice(variable(guard), yes, no);
            assert!(
                !Comparison::default().machine(Operand::Shared(&first), Operand::Shared(&changed))
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_syntax_preserves_captured_and_pointer_index_states() {
        use crate::kernel::{
            Address, AddressOffset, LoadKind, Pointer, ProgramType, SymbolicMemory, Variable,
        };
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let other = memory.clone().store(
            Address::null(),
            crate::kernel::test_terms::int32_literal_value(5),
        );
        let pointer = |retained_state: &SymbolicMemory| {
            Pointer::new(
                Address::new(
                    "indexed".into(),
                    AddressOffset::int32_scaled(
                        SharedMachineIntegerTerm::from_shared(
                            MachineIntegerType::Int32,
                            crate::kernel::WrittenMachineRead::named(
                                ProgramPoint::at(
                                    &(crate::kernel::intern_memory_ref(retained_state)),
                                ),
                                Box::new(Address::symbolic(Variable(712))),
                                LoadKind::Int32,
                            )
                            .producer(MachineIntegerType::Int32),
                        )
                        .unwrap(),
                        4,
                    ),
                ),
                ProgramType::Int32.ptr(),
            )
        };
        let captured = |retained_state: &SymbolicMemory, address| A::ArrayRef {
            point: Some(ProgramPoint::of_memory(retained_state)),
            pointer: ProgramValue::Pointer(address),
            element_type: ProgramType::Int32,
        };
        let left = captured(&memory, pointer(&memory));
        assert!(Comparison::default().argument(&left, &captured(&memory, pointer(&memory))));
        assert!(!Comparison::default().argument(&left, &captured(&other, pointer(&memory))));
        assert!(!Comparison::default().argument(&left, &captured(&memory, pointer(&other))));
    }

    #[test]
    fn retained_syntax_preserves_unchecked_evidence_and_hidden_declaration_class() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::{Address, ObjectTypeEvidence, Pointer, ProgramType};
        let _session = VerificationSession::enter();
        let base = Pointer::new(Address::null(), ProgramType::Int32.ptr());
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let evidence = |fingerprint| ObjectTypeEvidence {
            class: class.clone(),
            checked: false,
            premise_fingerprint: fingerprint,
            premises: Default::default(),
        };
        let a = base.clone().with_object_type_evidence(Some(evidence(1)));
        let b = base.clone().with_object_type_evidence(Some(evidence(2)));
        assert_eq!(a.object_type_evidence(), b.object_type_evidence());
        assert_eq!(a.object_class(), b.object_class());
        assert!(!Comparison::default().pointer_value(&a, &b));
        let checked = ObjectTypeEvidence::from(class);
        let a = base
            .clone()
            .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Short)))
            .with_object_type_evidence(Some(checked.clone()));
        let b = base
            .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Long)))
            .with_object_type_evidence(Some(checked));
        assert_eq!(a.object_origin_evidence(), b.object_origin_evidence());
        assert_eq!(a.object_class(), b.object_class());
        assert!(!Comparison::default().pointer_value(&a, &b));
        assert!(Comparison::default().pointer_value(&a, &a.clone()));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/kernel/api/contract_certification/retained_syntax.rs");
    }
}

#[cfg(test)]
mod float_call_tests {
    use super::*;
    #[test]
    fn certifying_stored_floats_checks_the_syntax_inside_identical_calls_and_conversions() {
        use crate::kernel::KernelFloatType::{Float32, Float64};
        use crate::kernel::{KernelTermExport, Variable};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = KernelTerm::variable(
            KernelType::Program(ProgramType::Float32),
            Variable(1_048_172),
        );
        let negation = KernelTerm::float_negate(Float32, variable.clone()).unwrap();
        let exports = KernelTermExport::float_export_count();
        for (input, admitted) in [(variable, true), (negation, false)] {
            let conversion =
                KernelTerm::float_convert(Float64, ProgramType::Float32, input.clone()).unwrap();
            let call = KernelTerm::float_call(Float64, "nested_value".into(), vec![(input, None)]);
            for root in [conversion, call] {
                let value = A::from(Float64.retain(root.clone()));
                assert_eq!(Comparison::default().argument(&value, &value), admitted);
                let mixed = [CallArgument::Shared(&root), CallArgument::Native(&value)];
                for [a, b] in [mixed, [mixed[1], mixed[0]]] {
                    assert_eq!(Comparison::default().call_argument(a, b), admitted);
                }
                assert!(!root.has_cached_machine_leaf());
            }
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }

    #[test]
    fn stored_float_match_certification_checks_the_body_without_opening_the_word() {
        use crate::kernel::{
            KernelFloatType, KernelMatch, KernelTermExport, KernelTermImport, Variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let scrutinee =
            KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(Vec::new()));
        let value = |id| {
            let format = KernelFloatType::Float32;
            let body =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id));
            let root = KernelMatch::test_arm(scrutinee.clone(), vec![], Default::default(), body)
                .into_term();
            A::from(format.retain(root))
        };
        let input = value(1_048_174);
        let exports = KernelTermExport::float_export_count();
        assert!(Comparison::default().argument(&input, &value(1_048_174)));
        assert!(!Comparison::default().argument(&input, &value(1_048_175)));
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }

    #[test]
    fn float_calls_keep_native_certification_admission_without_exports() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::{KernelFloatType, KernelTermExport, KernelTermImport};
        let check = |argument: A, alternate: KernelTerm, expected| {
            let format = KernelFloatType::Float32;
            let convert = |arg| {
                let call =
                    KernelTerm::float_call(format, "float_certification".into(), vec![(arg, None)]);
                KernelTerm::numeric_float_convert(ProgramType::Int32, format.program_type(), call)
                    .unwrap()
            };
            let root = convert(KernelTermImport::default().argument(&argument));
            let other = convert(alternate);
            assert_ne!(root, other);
            let exports = KernelTermExport::float_export_count();
            for (left, right) in [(&root, &other), (&other, &root)] {
                assert_eq!(
                    Comparison::default().machine(Operand::Shared(left), Operand::Shared(right)),
                    expected
                );
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
        };
        for (argument, expected) in [
            (
                A::from(ProgramValue::Bool(
                    crate::kernel::RetainedBool::byte_variable(Variable(1008213)),
                )),
                true,
            ),
            (A::from(ProgramValue::bool_constant(true)), true),
            (
                A::from(crate::kernel::test_terms::bool_literal_value(
                    MachineIntegerType::UInt32,
                    1,
                )),
                true,
            ),
            (A::from(crate::kernel::float32(Variable(1008210))), true),
            (
                A::Integer(crate::kernel::IntegerTerm::Variable(Variable(1008211)).into()),
                false,
            ),
        ] {
            let observed = KernelTerm::observed_written_argument_for_test(argument.clone());
            check(argument, observed, expected);
        }
        let format = KernelFloatType::Float32;
        let variable = Variable(1008212);
        let input = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
        let observed = KernelTerm::observed_written_argument_for_test(A::from(
            crate::kernel::float32(variable),
        ));
        let negate = |value| KernelTerm::float_negate(format, value).unwrap();
        check(
            A::from(format.retain(negate(input))),
            negate(observed),
            false,
        );
    }
}
