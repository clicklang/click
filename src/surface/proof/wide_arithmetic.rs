//! `arithmetic() using { ... }` on a linear `uint64` or `int64` order or
//! equality goal, or a linear `uint32` order goal, the certificate families
//! miss.
//!
//! A 64-bit goal is proved through its exact Integer observations, by the
//! steps a proof would write by hand: each listed 64-bit order premise is
//! restated over its observations by `close()`, each sum or difference in
//! the premises and the goal is shown to stay in range (an unsigned one does
//! not wrap, a signed one is defined) and then observed term by term by its
//! in-range identity, the Integer claim is composed with ordinary library
//! laws, and `close()` concludes the goal. It checks intrinsic type ranges
//! and the exact operation identities from their two stated bounds. The
//! checked steps are retained directly for expansion.
use super::smart_closures::{CitedPremise, Operand};
use super::*;
use crate::kernel::{CompareRelation, MachineOperandView};

/// Which integers a goal orders: the 64-bit ones, or `uint32`, whose order
/// this route reads only for an order goal ([`Carrier::of_order_goal`]).
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Carrier {
    UInt64,
    Int64,
    UInt32,
}

impl Carrier {
    /// [`Carrier::of`], and a `uint32` order: the goals and premises an
    /// `arithmetic() using` order bridge reads.
    fn of_order_goal(proposition: &Proposition) -> Option<Self> {
        let (format, relation, _) = proposition.machine_comparison_kind()?;
        if relation == CompareRelation::Equal {
            return None;
        }
        match format {
            MachineIntegerType::Int64 => Some(Self::Int64),
            MachineIntegerType::UInt64 => Some(Self::UInt64),
            MachineIntegerType::UInt32 => Some(Self::UInt32),
            _ => None,
        }
    }

    pub(super) fn of(proposition: &Proposition) -> Option<Self> {
        Self::of_order_goal(proposition).filter(|carrier| *carrier != Self::UInt32)
    }

    pub(super) fn name(self) -> &'static str {
        match self {
            Self::UInt64 => "uint64",
            Self::Int64 => "int64",
            Self::UInt32 => "uint32",
        }
    }

    /// Preserve the comparison's implicit promotion when emitting arguments
    /// for a bridge whose binders explicitly require a 64-bit value.
    pub(super) fn typed_literals(self, expression: &SyntaxTerm) -> SyntaxTerm {
        match expression {
            SyntaxTerm::IntegerLiteral(text) => {
                let value = match self {
                    Self::UInt64 => text
                        .parse::<u64>()
                        .ok()
                        .map(crate::kernel::program_expression::uint64_literal),
                    Self::Int64 => text
                        .parse::<i64>()
                        .ok()
                        .map(|value| ProgramExpression::value(ProgramValue::int64_literal(value))),
                    Self::UInt32 => text
                        .parse::<u32>()
                        .ok()
                        .map(|value| ProgramExpression::value(crate::kernel::uint32(value))),
                };
                value
                    .map(SyntaxTerm::ProgramExpression)
                    .unwrap_or_else(|| expression.clone())
            }
            SyntaxTerm::Add(left, right) => SyntaxTerm::Add(
                Box::new(self.typed_literals(left)),
                Box::new(self.typed_literals(right)),
            ),
            SyntaxTerm::Subtract(left, right) => SyntaxTerm::Subtract(
                Box::new(self.typed_literals(left)),
                Box::new(self.typed_literals(right)),
            ),
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                let read = at_operand(selector, expression);
                if matches!(read, SyntaxTerm::At { .. }) {
                    read
                } else {
                    self.typed_literals(&read)
                }
            }
            _ => expression.clone(),
        }
    }

    /// The bridge theorem `<type>_<stem>`.
    /// The machine format a goal of this carrier orders.
    pub(super) fn machine_type(self) -> crate::kernel::MachineIntegerType {
        match self {
            Self::UInt64 => crate::kernel::MachineIntegerType::UInt64,
            Self::Int64 => crate::kernel::MachineIntegerType::Int64,
            Self::UInt32 => crate::kernel::MachineIntegerType::UInt32,
        }
    }
}

/// How a premise or a goal relates its two sides.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Relation {
    Less,
    LessEqual,
    Equal,
}

/// `left < right`, `left <= right` or `left == right`, as the bridges state
/// them. A comparison written the other way round is read with its sides
/// exchanged, and so is a negated order: `not a < b` is `b <= a`, which
/// holds of every pair of values of one integer type. The last part says
/// whether the proposition is written in the bridge's own form.
pub(super) fn relation_parts(
    proposition: &SyntaxProposition,
) -> Option<(SyntaxTerm, SyntaxTerm, Relation, bool)> {
    if let SyntaxProposition::At {
        selector,
        proposition,
    } = proposition
    {
        let (lower, upper, relation, forward) = relation_parts(proposition)?;
        return Some((
            at_operand(selector, &lower),
            at_operand(selector, &upper),
            relation,
            forward,
        ));
    }
    let (proposition, negated) = match proposition {
        SyntaxProposition::Not(body) => (body.as_ref(), true),
        other => (other, false),
    };
    let SyntaxProposition::Comparison {
        left,
        operator,
        right,
    } = proposition
    else {
        return None;
    };
    let (lower, upper, relation, written_forward) = match (operator, negated) {
        (ComparisonOperator::LessThan, false) => (left, right, Relation::Less, true),
        (ComparisonOperator::LessEqual, false) => (left, right, Relation::LessEqual, true),
        (ComparisonOperator::GreaterThan, false) => (right, left, Relation::Less, false),
        (ComparisonOperator::GreaterEqual, false) => (right, left, Relation::LessEqual, false),
        (ComparisonOperator::Equal, false) => (left, right, Relation::Equal, true),
        (ComparisonOperator::LessThan, true) => (right, left, Relation::LessEqual, false),
        (ComparisonOperator::LessEqual, true) => (right, left, Relation::Less, false),
        (ComparisonOperator::GreaterThan, true) => (left, right, Relation::LessEqual, false),
        (ComparisonOperator::GreaterEqual, true) => (left, right, Relation::Less, false),
        _ => return None,
    };
    Some((lower.clone(), upper.clone(), relation, written_forward))
}

/// [`relation_parts`] for a comparison the kernel holds natively. One of
/// exact observations, `to_integer(a) <= to_integer(b)`, is that native
/// comparison of `a` and `b`, and is read as it.
fn native_relation_parts(
    proposition: &SyntaxProposition,
) -> Option<(SyntaxTerm, SyntaxTerm, Relation, bool)> {
    let (lower, upper, relation, forward) = relation_parts(proposition)?;
    let (lower, upper) = observed_sides(&lower, &upper).unwrap_or((lower, upper));
    Some((lower, upper, relation, forward))
}

/// The machine expressions a comparison of exact observations compares. An
/// Integer literal beside an observation, `5552 <= to_integer(n)`, is the
/// literal of the machine type observed.
fn observed_sides(left: &SyntaxTerm, right: &SyntaxTerm) -> Option<(SyntaxTerm, SyntaxTerm)> {
    let literal = |side: &SyntaxTerm| match side {
        SyntaxTerm::IntegerLiteral(_) => Some(side.clone()),
        _ => None,
    };
    match (observed(left), observed(right)) {
        (Some(left), Some(right)) => Some((left, right)),
        (Some(left), None) => Some((left, literal(right)?)),
        (None, Some(right)) => Some((literal(left)?, right)),
        (None, None) => None,
    }
}

/// The machine expression `expression` observes, when it is `to_integer(e)`.
pub(super) fn observed(expression: &SyntaxTerm) -> Option<SyntaxTerm> {
    match expression {
        SyntaxTerm::Call { name, arguments } if name == "to_integer" => {
            match arguments.as_slice() {
                [argument] => Some(argument.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Whether `proposition` compares two exact observations.
pub(super) fn compares_observations(proposition: &SyntaxProposition) -> bool {
    let proposition = match proposition {
        SyntaxProposition::Not(body) => body.as_ref(),
        other => other,
    };
    matches!(proposition, SyntaxProposition::Comparison { left, right, .. }
        if observed_sides(left, right).is_some())
}

/// Read linear arithmetic in its named state. Constants are independent
/// of memory; each other operand retains the selector checked by lowering.
fn at_operand(selector: &ProgramPointSelector, expression: &SyntaxTerm) -> SyntaxTerm {
    match expression {
        SyntaxTerm::IntegerLiteral(_) | SyntaxTerm::At { .. } | SyntaxTerm::Old(_) => {
            expression.clone()
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .value()
                .written_machine()
                .is_some_and(|(format, word)| {
                    use crate::kernel::{MachineIntegerType as M, WrittenMachineLeaf::Literal};
                    matches!(
                        (format, word.written_leaf()),
                        (M::UInt64, Some(Literal(M::UInt64, _)))
                            | (M::Int64, Some(Literal(M::Int64, _)))
                            | (M::UInt32, Some(Literal(M::UInt32 | M::Int32, _)))
                    )
                }) =>
        {
            expression.clone()
        }
        SyntaxTerm::Add(left, right) => SyntaxTerm::Add(
            Box::new(at_operand(selector, left)),
            Box::new(at_operand(selector, right)),
        ),
        SyntaxTerm::Subtract(left, right) => SyntaxTerm::Subtract(
            Box::new(at_operand(selector, left)),
            Box::new(at_operand(selector, right)),
        ),
        _ => SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(expression.clone()),
        },
    }
}

pub(super) fn relate(
    lower: SyntaxTerm,
    upper: SyntaxTerm,
    relation: Relation,
) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: lower,
        operator: match relation {
            Relation::Less => ComparisonOperator::LessThan,
            Relation::LessEqual => ComparisonOperator::LessEqual,
            Relation::Equal => ComparisonOperator::Equal,
        },
        right: upper,
    }
}

/// The exact Integer observation of a machine expression. The certificate
/// reads `to_integer(2u64)` as an atom, so spell a literal as its Integer.
/// A negative literal is a negation of the unsigned magnitude in Surface.
pub(super) fn to_integer(expression: &SyntaxTerm) -> SyntaxTerm {
    // A value read at a state is observed there: `at(s, to_integer(i))`.
    // A literal is the same at every state.
    if let SyntaxTerm::At {
        selector,
        expression,
    } = expression
    {
        return match to_integer(expression) {
            literal if is_literal_observation(&literal) => literal,
            observed => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(observed),
            },
        };
    }
    if let Some(constant) = wide_literal(expression) {
        return SyntaxTerm::signed_literal(constant);
    }
    SyntaxTerm::Call {
        name: "to_integer".to_string(),
        arguments: vec![expression.clone()].into(),
    }
}

pub(super) fn is_literal_observation(term: &SyntaxTerm) -> bool {
    matches!(term, SyntaxTerm::IntegerLiteral(_))
        || matches!(term, SyntaxTerm::Negate(inner) if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)))
}

fn wide_literal(value: &SyntaxTerm) -> Option<i128> {
    use crate::kernel::MachineIntegerType as M;
    value
        .machine_word(M::UInt64)
        .and_then(|word| word.uint64_constant())
        .map(i128::from)
        .or_else(|| {
            value
                .machine_word(M::Int64)?
                .int64_constant()
                .map(i128::from)
        })
        .or_else(|| {
            value
                .machine_word(M::UInt32)?
                .word32_constant()
                .map(i128::from)
        })
}

/// Selected native operands and the exact arithmetic on their observations.
/// A local holding a sum is an atom when read as a local. It supplies the
/// operation as well when a selected identity explicitly names that sum.
#[derive(Default)]
struct WideInputs {
    atoms: Vec<Operand>,
    operations: Vec<WideOperation>,
    atomic: std::collections::HashSet<crate::kernel::SharedIntegerTerm>,
    sums: std::collections::HashSet<crate::kernel::SharedIntegerTerm>,
}

struct WideOperation {
    spelling: SyntaxTerm,
    observed: Operand,
    exact: Operand,
    domain: Option<CitedPremise>,
}

impl WideInputs {
    /// Retain operands in evaluation order. Only a written operation incurs
    /// its own bounds. Reading a stored value never evaluates its producer.
    fn collect(
        &mut self,
        value: MachineOperandView<'_>,
        spelling: &SyntaxTerm,
        ty: MachineIntegerType,
    ) -> Option<Operand> {
        use crate::kernel::MachineBinaryOp::{Add, Subtract};
        crate::instrumentation::record_deterministic_work(1);
        let observed = Operand::observe(value, ty, spelling)?;
        let (left, right, subtract) = match spelling {
            SyntaxTerm::Add(a, b) => (a, b, false),
            SyntaxTerm::Subtract(a, b) => (a, b, true),
            _ => {
                if wide_literal(spelling).is_none()
                    && self.atomic.insert(observed.exact_value().clone())
                {
                    self.atoms.push(observed.clone());
                }
                return Some(observed);
            }
        };
        if !self.sums.insert(observed.exact_value().clone()) {
            return Some(observed);
        }
        let (_, op @ (Add | Subtract), [a, b]) = value.binary()? else {
            return None;
        };
        if (op == Subtract) != subtract {
            return None;
        }
        let a = self.collect(a, left, ty)?;
        let b = self.collect(b, right, ty)?;
        let domain = if ty == MachineIntegerType::Int64 {
            Some(CitedPremise::signed_sum_domain(value, spelling)?)
        } else {
            None
        };
        self.operations.push(WideOperation {
            spelling: spelling.clone(),
            observed: observed.clone(),
            exact: a.sum_or_difference(b, subtract),
            domain,
        });
        Some(observed)
    }

    /// The kernel can close `next == i + 1` by identity, leaving just
    /// `true`. The value bound to `next` still contains the exact machine
    /// operation. The equality chooses where to expose its operands.
    fn identity(
        &mut self,
        proof: &Proof<'_>,
        carrier: Carrier,
        left: &SyntaxTerm,
        right: &SyntaxTerm,
    ) {
        let Some(view) = proof.premise_fixed_state_view() else {
            return;
        };
        for alias in [left, right] {
            let Some(ProgramExpression::Variable(name)) =
                contract_expression_as_program_expression(alias)
            else {
                continue;
            };
            let Some((_, value)) = view
                .fixed_state
                .state
                .locals()
                .get(&name)
                .and_then(|v| v.written_machine())
            else {
                continue;
            };
            let ty = carrier.machine_type();
            self.collect(value, &carrier.typed_literals(left), ty);
            self.collect(value, &carrier.typed_literals(right), ty);
            break;
        }
    }

    fn operands(
        &mut self,
        [a, b]: [MachineOperandView<'_>; 2],
        carrier: Carrier,
        left: &SyntaxTerm,
        right: &SyntaxTerm,
    ) {
        self.collect(a, left, carrier.machine_type());
        self.collect(b, right, carrier.machine_type());
    }

    fn comparison(
        &mut self,
        fact: &Proposition,
        carrier: Carrier,
        left: &SyntaxTerm,
        right: &SyntaxTerm,
    ) {
        use crate::kernel::machine_integer::comparison::{
            directed_machine_comparison, structural_native_comparison_of_integer_observation,
        };
        let Proposition::ConditionIs(condition, truth) = fact else {
            return;
        };
        let native;
        let (relation, operands, truth) =
            if let Some((_, relation, operands)) = condition.producer_view().comparison() {
                (relation, operands, *truth)
            } else {
                let Some((converted, truth)) = structural_native_comparison_of_integer_observation(
                    condition.producer_view(),
                    *truth,
                ) else {
                    return;
                };
                native = converted;
                let Some((_, relation, operands)) = native.producer_view().comparison() else {
                    return;
                };
                (relation, operands, truth)
            };
        let (_, operands) = directed_machine_comparison(relation, operands, truth);
        self.operands(operands, carrier, left, right);
    }
}

/// An equality of a product, quotient, shift or mask belongs to its own
/// arithmetic family. Such an expression inside a sum is one operand.
fn linear(expression: &SyntaxTerm) -> bool {
    !matches!(
        expression,
        SyntaxTerm::Multiply(..)
            | SyntaxTerm::Divide(..)
            | SyntaxTerm::Remainder(..)
            | SyntaxTerm::ShiftLeft(..)
            | SyntaxTerm::RustShiftLeft(..)
            | SyntaxTerm::ShiftRight(..)
            | SyntaxTerm::RustShiftRight(..)
            | SyntaxTerm::BitwiseAnd(..)
            | SyntaxTerm::BitwiseOr(..)
            | SyntaxTerm::BitwiseXor(..)
            | SyntaxTerm::BitwiseNot(..)
            | SyntaxTerm::Negate(..)
            | SyntaxTerm::CUnary { .. }
            | SyntaxTerm::MemoryLoad { .. }
            | SyntaxTerm::If { .. }
    )
}

/// The 64-bit type a literal written in `expression` has, if one is.
fn literal_carrier(expression: &SyntaxTerm) -> Option<Carrier> {
    match expression {
        SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) => {
            literal_carrier(left).or_else(|| literal_carrier(right))
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .machine_word(crate::kernel::MachineIntegerType::UInt64)
                .is_some() =>
        {
            Some(Carrier::UInt64)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value
                .machine_word(crate::kernel::MachineIntegerType::Int64)
                .is_some() =>
        {
            Some(Carrier::Int64)
        }
        _ => None,
    }
}

pub(super) fn have(proposition: SyntaxProposition, proof: Vec<ProofStep>) -> ProofStep {
    ProofStep::Have {
        name: None,
        proposition,
        proof: Box::new(ProofCertificate::from_validated_steps(proof)),
    }
}

/// A comparison carried across the bridge. Select both readings from
/// the original operands. Equality shares a machine representation, so
/// the selected carrier also fixes how its words are observed.
struct BridgeComparison<'p> {
    operands: [MachineOperandView<'p>; 2],
    forward: CitedPremise,
    observation: CitedPremise,
}

impl<'p> BridgeComparison<'p> {
    fn new(
        kernel: &'p Proposition,
        carrier: Carrier,
        lower: &SyntaxTerm,
        upper: &SyntaxTerm,
        relation: Relation,
    ) -> Option<Self> {
        use crate::kernel::IntegerComparisonOperator as Op;
        use crate::kernel::machine_integer::comparison::{
            directed_machine_comparison, logical_condition_for_operand_views,
        };
        let Proposition::ConditionIs(condition, truth) = kernel else {
            return None;
        };
        let (format, op, operands) = condition.producer_view().comparison()?;
        let (order, [left, right]) = directed_machine_comparison(op, operands, *truth);
        use crate::kernel::machine_integer::Relation as Order;
        let (op, observed) = match (order, relation) {
            (Order::Less, Relation::Less) => (CompareRelation::LessThan, Op::LessThan),
            (Order::LessEqual, Relation::LessEqual) => (CompareRelation::LessEqual, Op::LessEqual),
            (Order::Equal, Relation::Equal) => (CompareRelation::Equal, Op::Equal),
            _ => return None,
        };
        let native = logical_condition_for_operand_views(format, op, [left, right]);
        let ty = carrier.machine_type();
        Some(Self {
            operands: [left, right],
            forward: CitedPremise {
                kernel: Proposition::condition_is(native, true),
                spelling: relate(lower.clone(), upper.clone(), relation),
            },
            observation: CitedPremise {
                kernel: CitedPremise::integer_relation(
                    observed,
                    left.observe(ty)?.into(),
                    right.observe(ty)?.into(),
                ),
                spelling: relate(to_integer(lower), to_integer(upper), relation),
            },
        })
    }
}

thread_local! {
    static BRIDGING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Marks the bridge's own steps. Its Integer claims have crossed the bridge:
/// the observed goal, `to_integer(a) < to_integer(b)`, reads as the native
/// goal it came from and would otherwise be bridged again.
struct BridgeScope;

impl BridgeScope {
    fn enter() -> Option<Self> {
        // Built only when entered: a guard built and dropped on a nested
        // entry would clear the flag the outer one holds.
        if BRIDGING.with(|bridging| bridging.replace(true)) {
            None
        } else {
            Some(BridgeScope)
        }
    }
}

impl Drop for BridgeScope {
    fn drop(&mut self) {
        BRIDGING.with(|bridging| bridging.set(false));
    }
}

impl<'a> Proof<'a> {}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod search;
