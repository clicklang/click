//! Ordinary proofs of the composition fragment of Integer arithmetic plans.
//! Node results use flat linear forms over the original source operands. A
//! node never embeds another node's source tree, even when the plan is a DAG.
use super::*;
use crate::kernel::machine_integer::{Relation, comparison::order_integer_operands};
use crate::kernel::{
    IntegerComparisonOperator as Op, IntegerNode, IntegerTerm, KernelIntegerOperator,
    SharedIntegerTerm,
};

/// A linear form over the plan's atoms, keyed by each atom's [`Atoms`] index.
#[derive(Clone, Default)]
struct Form {
    terms: BTreeMap<usize, BigInt>,
    constant: BigInt,
}

impl Form {
    fn scaled(&self, factor: &BigInt) -> Self {
        Self {
            terms: self
                .terms
                .iter()
                .filter_map(|(key, value)| {
                    let value = value * factor;
                    (!value.is_zero()).then_some((*key, value))
                })
                .collect(),
            constant: &self.constant * factor,
        }
    }
    fn add(&self, other: &Self) -> Self {
        let mut result = self.clone();
        result.constant += &other.constant;
        for (key, value) in &other.terms {
            *result.terms.entry(*key).or_default() += value;
        }
        result.terms.retain(|_, value| !value.is_zero());
        result
    }
}

/// The plan's atoms, indexed in order of first appearance in the plan walk.
/// A form lists its atoms in this order, never in interner-id order: an id
/// depends on which terms other live verifications interned first, so it
/// would make the written proof depend on thread timing.
#[derive(Default)]
struct Atoms {
    indices: std::collections::HashMap<u64, usize>,
    list: Vec<Operand>,
}

impl Atoms {
    /// The index of `term`'s atom, appending it with `surface` if new.
    fn index(&mut self, term: &SharedIntegerTerm, surface: SyntaxTerm) -> usize {
        let next = self.list.len();
        let index = *self.indices.entry(term.id()).or_insert(next);
        if index == next {
            self.list.push(Operand {
                term: term.clone(),
                surface,
            });
        }
        index
    }

    fn of(&self, term: &SharedIntegerTerm) -> Option<&Operand> {
        Some(&self.list[*self.indices.get(&term.id())?])
    }
}

struct Node {
    form: Form,
    equal: bool,
    claim: Comparison,
    semantic: IntegerAffineClaim,
}

fn literal_spelling(value: &BigInt) -> SyntaxTerm {
    // A fixed-width literal already carries its parsed bits. Observing it
    // keeps repeated large endpoints exact without repeatedly parsing an
    // arbitrary-precision decimal in every theorem argument.
    if value.is_positive()
        && value.bits() > 31
        && let Some(magnitude) = num_traits::ToPrimitive::to_u64(&value.abs())
    {
        let observed = SyntaxTerm::Call {
            name: "to_integer".into(),
            arguments: vec![SyntaxTerm::ProgramExpression(ProgramExpression::value(
                crate::kernel::ProgramValue::uint64_literal(magnitude),
            ))]
            .into(),
        };
        return observed;
    }
    surface_signed_integer_literal(value)
}
pub(super) fn literal(value: &BigInt) -> Operand {
    Operand {
        term: IntegerTerm::constant(value.clone()).into(),
        surface: literal_spelling(value),
    }
}

fn zero() -> Operand {
    literal(&BigInt::zero())
}

pub(super) fn add(a: Operand, b: Operand) -> Operand {
    Operand {
        term: IntegerTerm::Add(a.term, b.term).into(),
        surface: SyntaxTerm::Add(Box::new(a.surface), Box::new(b.surface)),
    }
}

pub(super) fn subtract(a: Operand, b: Operand) -> Operand {
    Operand {
        term: IntegerTerm::Subtract(a.term, b.term).into(),
        surface: SyntaxTerm::Subtract(Box::new(a.surface), Box::new(b.surface)),
    }
}

pub(super) fn multiply(a: Operand, b: Operand) -> Operand {
    Operand {
        term: IntegerTerm::Multiply(a.term, b.term).into(),
        surface: SyntaxTerm::Multiply(Box::new(a.surface), Box::new(b.surface)),
    }
}

pub(super) fn quotient(n: Operand, d: Operand) -> Operand {
    Operand {
        term: IntegerTerm::TruncatingQuotient(n.term, d.term).into(),
        surface: SyntaxTerm::Call {
            name: "truncating_quotient".into(),
            arguments: vec![n.surface, d.surface].into(),
        },
    }
}

pub(super) fn remainder(n: Operand, d: Operand) -> Operand {
    Operand {
        term: IntegerTerm::TruncatingRemainder(n.term, d.term).into(),
        surface: SyntaxTerm::Call {
            name: "truncating_remainder".into(),
            arguments: vec![n.surface, d.surface].into(),
        },
    }
}

pub(super) fn negate(value: Operand) -> Operand {
    Operand {
        term: IntegerTerm::Negate(value.term).into(),
        surface: SyntaxTerm::Negate(Box::new(value.surface)),
    }
}

#[derive(Clone)]
pub(super) struct Comparison {
    pub(super) left: Operand,
    pub(super) operator: Op,
    pub(super) right: Operand,
}

impl Comparison {
    /// The selected proposition fixes the relation, direction and carrier.
    /// Use its recorded source only to name the corresponding operands.
    pub(super) fn of_fact(fact: &CitedPremise) -> Option<Self> {
        let selected = reading(&fact.kernel)?;
        let named = observed_native_surface_comparison(&fact.kernel, &fact.spelling);
        let ordered = canonical_surface(&named)?;
        integer_surface_ordered_parts(&ordered)?;
        Some(selected.comparison(&ordered))
    }

    fn sides(&self) -> (Operand, Operand) {
        (self.left.clone(), self.right.clone())
    }

    fn kernel(&self) -> Proposition {
        CitedPremise::integer_relation(
            self.operator,
            self.left.term.clone(),
            self.right.term.clone(),
        )
    }

    fn spelling(&self) -> SyntaxProposition {
        comparison_spelling(
            self.left.surface.clone(),
            self.operator,
            self.right.surface.clone(),
        )
    }

    pub(super) fn cited(self) -> CitedPremise {
        CitedPremise {
            kernel: self.kernel(),
            spelling: comparison_spelling(self.left.surface, self.operator, self.right.surface),
        }
    }
}

fn compare(left: Operand, equal: bool, right: Operand) -> Comparison {
    Comparison {
        left,
        operator: if equal { Op::Equal } else { Op::LessEqual },
        right,
    }
}

pub(super) fn integer_law(
    name: &str,
    arguments: Vec<Operand>,
    premises: Vec<CitedPremise>,
) -> (TheoremApplication, Vec<CitedPremise>) {
    (
        TheoremApplication {
            name: format!("click::integer::{name}"),
            arguments: arguments
                .into_iter()
                .map(|arg| arg.surface)
                .collect::<Vec<_>>()
                .into(),
        },
        premises,
    )
}

pub(super) fn relation(left: &Operand, operator: Op, right: &Operand) -> CitedPremise {
    CitedPremise {
        kernel: CitedPremise::integer_relation(operator, left.term.clone(), right.term.clone()),
        spelling: comparison_spelling(left.surface.clone(), operator, right.surface.clone()),
    }
}

pub(super) fn less_equal(left: &Operand, right: &Operand) -> CitedPremise {
    relation(left, Op::LessEqual, right)
}

fn comparison_spelling(a: SyntaxTerm, op: Op, b: SyntaxTerm) -> SyntaxProposition {
    // A detached reflexivity or substitution identity has no surrounding
    // Integer operand. Keep constant arithmetic exact in that position too.
    let mut pending = vec![&a, &b];
    let mut closed = true;
    while let Some(term) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match term {
            SyntaxTerm::IntegerLiteral(_) => {}
            SyntaxTerm::Negate(value) => pending.push(value),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => pending.extend([left.as_ref(), right.as_ref()]),
            _ => {
                closed = false;
                break;
            }
        }
    }
    let a = if closed {
        super::super::surface_synthesis::integer_typed_expression(a)
    } else {
        a
    };
    SyntaxProposition::Comparison {
        left: a,
        operator: match op {
            Op::Equal => ComparisonOperator::Equal,
            Op::NotEqual => ComparisonOperator::NotEqual,
            Op::LessEqual => ComparisonOperator::LessEqual,
            Op::LessThan => ComparisonOperator::LessThan,
            Op::GreaterEqual => ComparisonOperator::GreaterEqual,
            Op::GreaterThan => ComparisonOperator::GreaterThan,
        },
        right: b,
    }
}

/// A plan carries its actual goals and evidence until the driver checks
/// them. Only the driver's resulting ordinary proof uses surface steps.
pub(super) enum Step {
    Have(Box<CitedPremise>, Vec<Step>),
    Apply {
        law: &'static str,
        arguments: Vec<Operand>,
        premises: Vec<CitedPremise>,
    },
    Close,
    Both([Option<Arc<SyntaxProposition>>; 2]),
}

fn have(claim: Comparison, body: Vec<Step>) -> Step {
    Step::Have(Box::new(claim.cited()), body)
}

fn integer_application(
    law: &'static str,
    arguments: Vec<Operand>,
    premises: Vec<Comparison>,
) -> Step {
    Step::Apply {
        law,
        arguments,
        premises: premises.into_iter().map(Comparison::cited).collect(),
    }
}

fn computational_fact(claim: Comparison) -> Step {
    // An empty generated body asks run_scope to build a goal-local proof.
    have(claim, Vec::new())
}

fn expression(form: &Form, atoms: &Atoms) -> Operand {
    if form.terms.is_empty() {
        // The callee supplies Integer context for a theorem argument;
        // compare() adds a lexical type only to detached constant claims.
        return literal(&form.constant);
    }

    let mut result = None;
    for (key, coefficient) in &form.terms {
        let term = atoms.list[*key].clone();
        let term = if coefficient.is_one() {
            term
        } else if coefficient == &BigInt::from(-1) {
            negate(term)
        } else {
            multiply(literal(coefficient), term)
        };
        result = Some(match result {
            None => term,
            Some(previous) => add(previous, term),
        });
    }
    if !form.constant.is_zero() || result.is_none() {
        let constant = literal(&form.constant);
        result = Some(match result {
            None => constant,
            Some(previous) => add(previous, constant),
        });
    }
    result.expect("a linear form includes its zero")
}

/// The two sides `left <= right` of `form <= 0`: its positive terms on the
/// left and its negative terms, negated, on the right.
fn form_sides(form: &Form, atoms: &Atoms) -> (Operand, Operand) {
    let (mut left, mut right) = (Form::default(), Form::default());
    for (key, coefficient) in &form.terms {
        if coefficient.is_positive() {
            left.terms.insert(*key, coefficient.clone());
        } else {
            right.terms.insert(*key, -coefficient);
        }
    }
    if form.constant.is_positive() {
        left.constant = form.constant.clone();
    } else {
        right.constant = -&form.constant;
    }
    (expression(&left, atoms), expression(&right, atoms))
}

/// The number of written nodes in `term`.
fn spelled_size(term: &SyntaxTerm) -> usize {
    let mut size = 0;
    super::super::fixed_state_proofs::conversion_conditions::walk_written_expressions(
        term,
        &mut |_| size += 1,
    );
    size
}

/// The value of a written Integer literal, `5` or `-5`.
fn written_literal(surface: &SyntaxTerm) -> Option<BigInt> {
    match surface {
        SyntaxTerm::IntegerLiteral(digits) => digits.parse().ok(),
        SyntaxTerm::Negate(value) => match value.as_ref() {
            SyntaxTerm::IntegerLiteral(digits) => digits.parse::<BigInt>().ok().map(|v| -v),
            _ => None,
        },
        _ => None,
    }
}

/// The linear form of one written comparison side.
///
/// A side `s + c`, `c + s`, `s - c` or `c - s`, whose lowered term is the
/// same operation with the written nonzero literal `c` as its constant
/// operand, is the form of `s` with that constant applied. So `x1 + 1` and
/// `x1` share the atom `x1` and cancel, and a node composed along a chain
/// is spelled by its own claim, not by every side composed before it.
///
/// The constant operand is what shows that the lowered operation is the
/// written one, operand for operand: a lowering that folded a zero operand
/// away leaves no such constant beside the other. A product stays one atom:
/// splitting off its factor leaves scaled atoms that each node's identity
/// must then normalize. Any other side is one atom, spelled as written.
///
/// Only the difference form splits a side (`split`): a native plan renders
/// each premise side from its form, so a split `x - 1` there would read
/// `x + -1`, which is not the written fact.
fn operand(term: &SharedIntegerTerm, surface: SyntaxTerm, split: bool, atoms: &mut Atoms) -> Form {
    if let Some(constant) = term.as_constant() {
        return Form {
            constant: constant.clone(),
            ..Form::default()
        };
    }
    // `IntegerTerm::add` and `subtract` fold a zero operand, so only a
    // nonzero constant shows that the operation was kept as written.
    let kept = |kernel: &SharedIntegerTerm, written: &SyntaxTerm| {
        kernel
            .as_constant()
            .filter(|value| !value.is_zero())
            .is_some_and(|value| written_literal(written).as_ref() == Some(value))
    };
    let constant = |value: &BigInt| Form {
        constant: value.clone(),
        ..Form::default()
    };
    let negative = BigInt::from(-1);
    match (term.node(), &surface) {
        _ if !split => {}
        (
            IntegerNode::Binary(KernelIntegerOperator::Add, left, right),
            SyntaxTerm::Add(written_left, written_right),
        ) => {
            if kept(&right, written_right) {
                return operand(&left, written_left.as_ref().clone(), true, atoms)
                    .add(&constant(right.as_constant().expect("checked constant")));
            }
            if kept(&left, written_left) {
                return constant(left.as_constant().expect("checked constant")).add(&operand(
                    &right,
                    written_right.as_ref().clone(),
                    true,
                    atoms,
                ));
            }
        }
        (
            IntegerNode::Binary(KernelIntegerOperator::Subtract, left, right),
            SyntaxTerm::Subtract(written_left, written_right),
        ) => {
            if kept(&right, written_right) {
                return operand(&left, written_left.as_ref().clone(), true, atoms).add(
                    &constant(right.as_constant().expect("checked constant")).scaled(&negative),
                );
            }
            if kept(&left, written_left) {
                return constant(left.as_constant().expect("checked constant")).add(
                    &operand(&right, written_right.as_ref().clone(), true, atoms).scaled(&negative),
                );
            }
        }
        _ => {}
    }
    let index = atoms.index(term, surface);
    Form {
        terms: BTreeMap::from([(index, BigInt::one())]),
        constant: BigInt::zero(),
    }
}

/// Whether a goal operand is written exactly as the plan spells it: its
/// constant's literal, or its atom's spelling with no Integer `let` on it.
fn spelled_as_plan_atom(term: &SharedIntegerTerm, surface: &SyntaxTerm, atoms: &Atoms) -> bool {
    if let Some(constant) = term.as_constant() {
        return literal_spelling(constant) == *surface;
    }
    !integer_let_spine(surface) && atoms.of(term).is_some_and(|atom| atom.surface == *surface)
}

/// Whether an Integer `let` occurs on a term's arithmetic spine.
fn integer_let_spine(term: &SyntaxTerm) -> bool {
    let mut pending = vec![term];
    while let Some(node) = pending.pop() {
        match node {
            SyntaxTerm::Let {
                click_type: Some(ClickType::Integer),
                ..
            } => return true,
            SyntaxTerm::Negate(value) => pending.push(value),
            SyntaxTerm::Add(a, b) | SyntaxTerm::Subtract(a, b) | SyntaxTerm::Multiply(a, b) => {
                pending.extend([a.as_ref(), b.as_ref()])
            }
            _ => {}
        }
    }
    false
}

pub(super) fn is_non_strict_integer_comparison(proposition: &Proposition) -> bool {
    matches!(
        proposition.written_integer_comparison(),
        Some((Op::LessEqual | Op::GreaterEqual | Op::Equal, _, true))
    )
}

#[derive(Clone)]
struct Reading {
    left: SharedIntegerTerm,
    right: SharedIntegerTerm,
    equal: bool,
    strict: bool,
}

impl Reading {
    /// Keep the carrier and direction chosen by the kernel. The canonical
    /// source supplies only the corresponding written operands.
    fn comparison(&self, canonical: &SyntaxProposition) -> Comparison {
        let (left, _, right) = integer_surface_ordered_parts(canonical).expect("ordered source");
        let operand = |term: &SharedIntegerTerm, surface: SyntaxTerm| Operand {
            term: term.clone(),
            // A native constant expression can have a different tree as an
            // Integer theorem argument. Spell its evaluated value instead.
            surface: term.as_constant().map(literal_spelling).unwrap_or(surface),
        };
        Comparison {
            left: operand(&self.left, left),
            operator: if self.equal {
                Op::Equal
            } else if self.strict {
                Op::LessThan
            } else {
                Op::LessEqual
            },
            right: operand(&self.right, right),
        }
    }
}

fn reading(proposition: &Proposition) -> Option<Reading> {
    let mut proposition = proposition;
    let mut negative = false;
    while let Proposition::Not(body) = proposition {
        negative = !negative;
        proposition = body;
    }
    let Proposition::ConditionIs(condition, truth) = proposition else {
        return None;
    };
    let truth = *truth != negative;
    if condition.producer_view().comparison().is_some() {
        let observed =
            crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
                &Proposition::condition_is(condition.clone(), truth),
            )
            .into_iter()
            .next()?;
        return reading(&observed);
    }
    let (operator, operands, _) = proposition.written_integer_comparison()?;
    let (relation, left, right) = order_integer_operands(operator, operands, truth);
    match relation {
        Relation::NotEqual => None,
        _ => Some(Reading {
            left,
            right,
            equal: relation == Relation::Equal,
            strict: relation == Relation::Less,
        }),
    }
}

/// Enumerate the kernel's Integer carriers for a cited fact, including
/// native comparisons under negation. Keep the original comparison when
/// it already has an Integer carrier.
fn integer_readings(proposition: &Proposition) -> Vec<Proposition> {
    let mut source = proposition;
    let mut negative = false;
    while let Proposition::Not(inner) = source {
        negative = !negative;
        source = inner;
    }
    let native = match source {
        Proposition::ConditionIs(condition, truth) => {
            Proposition::condition_is(condition.clone(), *truth != negative)
        }
        other => other.clone(),
    };
    let readings =
        crate::kernel::machine_integer::comparison::integer_readings_with_promotions(&native);
    if readings.is_empty() {
        vec![proposition.clone()]
    } else {
        readings
    }
}

/// Native equalities and promoted comparisons can have more than one exact
/// Integer reading. Use the carrier selected by the plan's named result.
fn reading_matching(proposition: &Proposition, claim: &IntegerAffineClaim) -> Option<Reading> {
    let readings = integer_readings(proposition);
    readings.iter().find_map(|proposition| {
        (integer_affine_claim(proposition).as_ref() == Some(claim))
            .then(|| reading(proposition))
            .flatten()
    })
}

/// Order planners use kernel operands for matching. The citation's
/// original spelling is kept separately for the theorem application.
pub(super) fn less_equal_readings(
    proposition: &Proposition,
) -> impl Iterator<Item = (SharedIntegerTerm, SharedIntegerTerm)> {
    integer_readings(proposition)
        .into_iter()
        .filter_map(|p| integer_less_equal_parts(&p))
}

/// The operands `(a, b)` of an Integer order goal read as `a <= b`: a
/// written `<=` or `>=`, or a negated strict order, through any number of
/// negations. Decided from the kernel goal alone.
pub(super) fn integer_less_equal_parts(
    goal: &Proposition,
) -> Option<(SharedIntegerTerm, SharedIntegerTerm)> {
    use crate::kernel::IntegerComparisonOperator as Op;
    let mut goal = goal;
    let mut negated = false;
    while let Proposition::Not(inner) = goal {
        negated = !negated;
        goal = inner;
    }
    let (operator, [left, right], truth) = goal.written_integer_comparison()?;
    match (operator, truth != negated) {
        (Op::LessEqual, true) | (Op::GreaterThan, false) => Some((left, right)),
        (Op::GreaterEqual, true) | (Op::LessThan, false) => Some((right, left)),
        _ => None,
    }
}

pub(super) fn canonical_surface(surface: &SyntaxProposition) -> Option<SyntaxProposition> {
    let anchored = surface_comparison_with_anchored_operands(surface);
    let mut surface = &anchored;
    let mut negative = false;
    while let SyntaxProposition::Not(body) = surface {
        negative = !negative;
        surface = body;
    }
    let SyntaxProposition::Comparison {
        left,
        operator,
        right,
    } = surface
    else {
        return None;
    };
    let operator = if negative {
        operator.complement()?
    } else {
        *operator
    };
    let (left, operator, right) = match operator {
        ComparisonOperator::GreaterEqual => {
            (right.clone(), ComparisonOperator::LessEqual, left.clone())
        }
        ComparisonOperator::GreaterThan => {
            (right.clone(), ComparisonOperator::LessThan, left.clone())
        }
        operator => (left.clone(), operator, right.clone()),
    };
    Some(SyntaxProposition::Comparison {
        left,
        operator,
        right,
    })
}

fn prepare_relation(
    relation: Reading,
    canonical: &SyntaxProposition,
    source: &SyntaxProposition,
    atoms: &mut Atoms,
) -> (Form, bool, Vec<Step>) {
    let mut ordered = relation.comparison(canonical);
    let (mut left, right) = ordered.sides();
    let mut form = operand(&left.term, left.surface.clone(), true, atoms)
        .add(&operand(&right.term, right.surface.clone(), true, atoms).scaled(&BigInt::from(-1)));
    let mut body = Vec::new();
    if &ordered.spelling() != source {
        body.push(have(ordered.clone(), vec![Step::Close]));
    }
    if relation.strict {
        form.constant += 1;
        let shifted = compare(
            add(left.clone(), literal(&BigInt::one())),
            false,
            right.clone(),
        );
        body.push(have(
            shifted.clone(),
            vec![integer_application(
                "add_one_le_of_lt",
                vec![left.clone(), right.clone()],
                vec![ordered],
            )],
        ));
        left = add(left, literal(&BigInt::one()));
        ordered = shifted;
    }
    let target = compare(expression(&form, atoms), relation.equal, zero());
    if !relation.equal {
        let value = expression(&form, atoms);
        let identity = compare(value.clone(), true, subtract(left.clone(), right.clone()));
        body.push(computational_fact(identity.clone()));
        body.push(integer_application(
            "le_difference",
            vec![left, right, value],
            vec![ordered, identity],
        ));
        return (form, false, body);
    }

    let shifted = compare(subtract(left.clone(), right.clone()), true, zero());
    body.push(have(
        shifted.clone(),
        vec![integer_application(
            "equal_difference",
            vec![left, right],
            vec![ordered],
        )],
    ));
    body.extend(transfer(&target, &shifted));
    (form, relation.equal, body)
}

/// [`prepare_relation`] for a native plan: the premise keeps its written
/// order `left <= right` (or `left == right`), after `add_one_le_of_lt` for a
/// strict one, instead of moving to `left - right <= 0`. Returns the claim's
/// two sides; the form is still `left - right`.
fn prepare_native_relation(
    relation: Reading,
    canonical: &SyntaxProposition,
    source: &SyntaxProposition,
    atoms: &mut Atoms,
) -> (Form, bool, (Operand, Operand), Vec<Step>) {
    let ordered = relation.comparison(canonical);
    let left_form = operand(&relation.left, ordered.left.surface, false, atoms);
    let right_form = operand(&relation.right, ordered.right.surface, false, atoms);
    let mut form = left_form.add(&right_form.scaled(&BigInt::from(-1)));
    // Each side keeps the plan's atom spellings, as the identities relating
    // the plan's forms to the written operands expect.
    let mut left = expression(&left_form, atoms);
    let right = expression(&right_form, atoms);
    let ordered = Comparison {
        left: left.clone(),
        operator: ordered.operator,
        right: right.clone(),
    };
    let mut body = Vec::new();
    if relation.strict {
        if &ordered.spelling() != source {
            body.push(have(ordered.clone(), vec![Step::Close]));
        }
        form.constant += 1;
        body.push(integer_application(
            "add_one_le_of_lt",
            vec![left.clone(), right.clone()],
            vec![ordered],
        ));
        left = add(left, literal(&BigInt::one()));
    } else {
        body.push(Step::Close);
    }
    (form, relation.equal, (left, right), body)
}

/// Whether a plan is summed in written order ([`prepare_native_relation`]):
/// its order premises, scales, sums, constant tautologies and equality
/// directions keep their sides, and only the conclusion moves to difference
/// form, once. Other node kinds, an equality result, a negated goal and a
/// refutation keep the difference-form emitter. Decided from the plan
/// before any step is emitted.
fn native_plan(
    plan: &IntegerArithmeticPlan,
    used: &BTreeSet<usize>,
    uses_negated_goal: bool,
    contradictory: bool,
) -> bool {
    let order = |claim: &IntegerAffineClaim| claim.relation == IntegerAffineRelation::LessEqual;
    !uses_negated_goal
        && !contradictory
        && order(node_claim(&plan.nodes[plan.conclusion]))
        && used.iter().all(|index| match &plan.nodes[*index] {
            IntegerArithmeticNode::Premise { .. }
            | IntegerArithmeticNode::TypeRange { .. }
            | IntegerArithmeticNode::OperationBound { .. }
            | IntegerArithmeticNode::EqualityToLessEqual { .. } => true,
            IntegerArithmeticNode::Add { result, .. }
            | IntegerArithmeticNode::Trivial { result } => order(result),
            IntegerArithmeticNode::Scale {
                result,
                coefficient,
                ..
            } => order(result) && !coefficient.is_negative(),
            _ => false,
        })
}

/// When the last addition weakens a bound by a constant k <= 0, spell
/// that same difference from the bound's literal endpoint. For x <= b,
/// use b <= b - k so the addition can be a single transitivity step.
fn constant_bound_sides(
    plan: &IntegerArithmeticPlan,
    index: usize,
    constant: &BigInt,
    nodes: &BTreeMap<usize, Node>,
) -> Option<(Operand, Operand)> {
    let IntegerArithmeticNode::Add { left, right, .. } = &plan.nodes[plan.conclusion] else {
        return None;
    };
    let other = if index == *right {
        left
    } else if index == *left {
        right
    } else {
        return None;
    };
    let (a, b) = nodes.get(other)?.claim.sides();
    if let Some(upper) = written_literal(&b.surface) {
        return Some((b.clone(), literal(&(upper - constant))));
    }
    let lower = written_literal(&a.surface)?;
    Some((literal(&(lower + constant)), a.clone()))
}

/// One node of a [`native_plan`]: its form, whether it is an equality, its
/// written sides and the steps that establish `left <= right` (or `==`)
/// from the nodes before it. `None` declines the plan's ordinary proof, as
/// the difference-form emitter does for an unreadable source.
#[allow(clippy::type_complexity)]
fn native_node(
    plan: &IntegerArithmeticPlan,
    index: usize,
    pairs: &[(Proposition, SyntaxProposition)],
    ranges: &[SpelledBound],
    nodes: &BTreeMap<usize, Node>,
    atoms: &mut Atoms,
) -> Option<(Form, bool, (Operand, Operand), Vec<Step>)> {
    let sides = |node: &Node| node.claim.sides();
    Some(match &plan.nodes[index] {
        IntegerArithmeticNode::Premise { index, result } => {
            let (kernel, source) = &pairs[*index];
            let observed = observed_native_surface_comparison(kernel, source);
            let relation = reading_matching(kernel, result)?;
            let canonical = canonical_surface(&observed)?;
            prepare_native_relation(relation, &canonical, source, atoms)
        }
        node @ (IntegerArithmeticNode::TypeRange { value, upper, .. }
        | IntegerArithmeticNode::OperationBound { value, upper, .. }) => {
            let kind = if matches!(node, IntegerArithmeticNode::TypeRange { .. }) {
                BoundSource::TypeRange
            } else {
                BoundSource::Operation
            };
            let source = spelled_bound(ranges, kind, value, *upper)?;
            let relation = reading_matching(&source.kernel, node_claim(node))?;
            let canonical = canonical_surface(&source.spelling)?;
            let (form, equal, sides, mut body) =
                prepare_native_relation(relation, &canonical, &source.spelling, atoms);
            // Restate the established bound only if the plan uses a different spelling.
            if compare(sides.0.clone(), equal, sides.1.clone()).spelling() != source.spelling {
                body.insert(0, Step::Have(Box::new(source), vec![Step::Close]));
            }
            (form, equal, sides, body)
        }
        IntegerArithmeticNode::EqualityToLessEqual {
            source, reverse, ..
        } => {
            let source = &nodes[source];
            let (left, right) = sides(source);
            let (law, sides, form) = if *reverse {
                (
                    "ge_of_eq",
                    (right, left.clone()),
                    source.form.scaled(&BigInt::from(-1)),
                )
            } else {
                ("le_of_eq", (left.clone(), right), source.form.clone())
            };
            let arguments = if *reverse {
                vec![sides.1.clone(), sides.0.clone()]
            } else {
                vec![sides.0.clone(), sides.1.clone()]
            };
            let body = vec![integer_application(
                law,
                arguments,
                vec![source.claim.clone()],
            )];
            (form, false, sides, body)
        }
        IntegerArithmeticNode::Add { left, right, .. } => {
            let (left, right) = (&nodes[left], &nodes[right]);
            let ((a, b), (c, d)) = (sides(left), sides(right));
            let form = left.form.add(&right.form);
            let (normal_left, normal_right) = form_sides(&form, atoms);
            let limit =
                2 * (spelled_size(&normal_left.surface) + spelled_size(&normal_right.surface));
            // When the plan composes a <= b and b <= c, transitivity
            // eliminates b directly. Keep the same size limit as for a
            // sum, even when the two outer endpoints share other atoms.
            let chain = if b == c {
                Some((&a, &b, &d, left, right))
            } else if d == a {
                Some((&c, &d, &b, right, left))
            } else {
                None
            };
            if let Some((first, middle, last, lower, upper)) = chain
                && spelled_size(&first.surface) + spelled_size(&last.surface) <= limit
            {
                let step = integer_application(
                    "le_trans",
                    vec![first.clone(), middle.clone(), last.clone()],
                    vec![lower.claim.clone(), upper.claim.clone()],
                );
                return Some((form, false, (first.clone(), last.clone()), vec![step]));
            }
            let sum = integer_application(
                "add_le",
                vec![a.clone(), b.clone(), c.clone(), d.clone()],
                vec![left.claim.clone(), right.claim.clone()],
            );
            let (sum_left, sum_right) = (add(a, c), add(b, d));
            // An atom the two sides cancel would stay in the summed spelling
            // and grow every later step along a chain. Such a sum is restated
            // once with its own form's sides.
            let cancels = left.form.terms.iter().any(|(key, coefficient)| {
                right
                    .form
                    .terms
                    .get(key)
                    .is_some_and(|other| coefficient.is_positive() != other.is_positive())
            });
            // A node summed with itself, or with a node that shares its
            // inputs, would spell each shared input once per use: doubling a
            // sum k times writes 2^k atoms. Such a sum is restated once with
            // its form's sides, so every spelling stays within twice its
            // form's own.
            let grows = spelled_size(&sum_left.surface) + spelled_size(&sum_right.surface) > limit;
            if !cancels && !grows {
                return Some((form, false, (sum_left, sum_right), vec![sum]));
            }
            let summed = compare(sum_left.clone(), false, sum_right.clone());
            let identity = compare(
                subtract(sum_left.clone(), sum_right.clone()),
                true,
                subtract(normal_left.clone(), normal_right.clone()),
            );
            let body = vec![
                have(summed.clone(), vec![sum]),
                computational_fact(identity.clone()),
                integer_application(
                    "le_rearrange",
                    vec![
                        sum_left,
                        sum_right,
                        normal_left.clone(),
                        normal_right.clone(),
                    ],
                    vec![summed, identity],
                ),
            ];
            (form, false, (normal_left, normal_right), body)
        }
        IntegerArithmeticNode::Scale {
            source,
            coefficient,
            ..
        } => {
            let source = &nodes[source];
            let (left, right) = sides(source);
            let factor = literal(coefficient);
            let positive = compare(zero(), false, factor.clone());
            let body = vec![
                computational_fact(positive.clone()),
                integer_application(
                    "multiply_order_nonnegative",
                    vec![left.clone(), right.clone(), factor.clone()],
                    vec![source.claim.clone(), positive],
                ),
            ];
            (
                source.form.scaled(coefficient),
                false,
                (multiply(left, factor.clone()), multiply(right, factor)),
                body,
            )
        }
        IntegerArithmeticNode::Trivial { result } => (
            Form {
                constant: result.constant.clone(),
                ..Form::default()
            },
            false,
            constant_bound_sides(plan, index, &result.constant, nodes)
                .unwrap_or_else(|| (literal(&result.constant), zero())),
            vec![Step::Close],
        ),
        _ => return None,
    })
}

fn restore(target: &Comparison, node: &Node, atoms: &Atoms) -> Vec<Step> {
    let equal = target.operator == Op::Equal;
    let (left, right) = target.sides();
    if !equal {
        let value = expression(&node.form, atoms);
        let identity = compare(value.clone(), true, subtract(left.clone(), right.clone()));
        return vec![
            computational_fact(identity.clone()),
            integer_application(
                "difference_le",
                vec![left, right, value],
                vec![node.claim.clone(), identity],
            ),
        ];
    }
    let value = expression(&node.form, atoms);
    let reflexive = compare(right.clone(), equal, right.clone());
    let fact = compare(
        add(value.clone(), right.clone()),
        equal,
        add(zero(), right.clone()),
    );
    let mut body = vec![have(
        fact.clone(),
        vec![integer_application(
            if equal { "equal_add" } else { "add_le" },
            vec![value, zero(), right.clone(), right],
            vec![node.claim.clone(), reflexive],
        )],
    )];
    body.extend(transfer(target, &fact));
    body
}

fn negation(proposition: &Proposition) -> Proposition {
    match proposition {
        Proposition::ConditionIs(term, value) => Proposition::condition_is(term.clone(), !value),
        Proposition::Not(body) => body.as_ref().clone(),
        _ => Proposition::Not(Box::new(proposition.clone())),
    }
}

fn disequality_operands(proposition: &Proposition) -> Vec<(SharedIntegerTerm, SharedIntegerTerm)> {
    let mut p = proposition;
    let mut negative = false;
    while let Proposition::Not(body) = p {
        negative = !negative;
        p = body;
    }
    let Proposition::ConditionIs(c, v) = p else {
        return Vec::new();
    };
    if c.producer_view().comparison().is_some() {
        return crate::kernel::machine_integer::comparison::integer_readings_with_promotions(
            &Proposition::condition_is(c.clone(), *v != negative),
        )
        .iter()
        .flat_map(disequality_operands)
        .collect();
    }
    match p.written_integer_comparison() {
        Some((Op::NotEqual, [a, b], truth)) if truth != negative => vec![(a, b)],
        Some((Op::Equal, [a, b], truth)) if truth == negative => vec![(a, b)],
        _ => Vec::new(),
    }
}

fn strict_node(
    proof: &Proof<'_>,
    bound: &Node,
    disequal: &(Proposition, SyntaxProposition),
    atoms: &mut Atoms,
) -> Result<(Form, bool, Vec<Step>), ClickError> {
    let observed = observed_native_surface_comparison(&disequal.0, &disequal.1);
    let (a, b, reverse) = disequality_operands(&disequal.0)
        .into_iter()
        .find_map(|(a, b)| {
            for reverse in [false, true] {
                let (left, right) = if reverse { (&b, &a) } else { (&a, &b) };
                let forward = Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::LessEqual
                        .written(left.clone(), right.clone()),
                    true,
                );
                if integer_affine_claim(&forward).as_ref() == Some(&bound.semantic) {
                    return Some(if reverse { (b, a, true) } else { (a, b, false) });
                }
            }
            None
        })
        .ok_or_else(|| proof.step_error("Integer strictness requires its bound's disequality"))?;
    let canonical = canonical_surface(&observed)
        .ok_or_else(|| proof.step_error("Integer disequality has no comparison spelling"))?;
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::NotEqual,
        right,
    } = canonical
    else {
        return Err(proof.step_error("Integer strictness requires a disequality spelling"));
    };
    let (mut left, mut right) = (left, right);
    if reverse {
        std::mem::swap(&mut left, &mut right);
    }
    let left = Operand {
        term: a.clone(),
        surface: left,
    };
    let right = Operand {
        term: b.clone(),
        surface: right,
    };
    let ordered = compare(left.clone(), false, right.clone());
    let neq = Comparison {
        left: left.clone(),
        operator: Op::NotEqual,
        right: right.clone(),
    };
    let strict = Comparison {
        left: left.clone(),
        operator: Op::LessThan,
        right: right.clone(),
    };
    let spelling = strict.spelling();
    let mut body = vec![
        have(ordered.clone(), restore(&ordered, bound, atoms)),
        have(neq.clone(), vec![Step::Close]),
        have(
            strict.clone(),
            vec![integer_application(
                "lt_of_le_of_ne",
                vec![left, right],
                vec![ordered, neq],
            )],
        ),
    ];
    let (form, equal, tail) = prepare_relation(
        Reading {
            left: a,
            right: b,
            equal: false,
            strict: true,
        },
        &spelling,
        &spelling,
        atoms,
    );
    body.extend(tail);
    Ok((form, equal, body))
}

// When a linear refutation uses the negated goal once, cancel that
// assumption in the plan itself. The remaining selected facts prove the
// goal directly; there is no reason to construct a double-negation proof.
fn direct_refutation(
    plan: &IntegerArithmeticPlan,
    goal: &IntegerAffineClaim,
) -> Option<IntegerArithmeticPlan> {
    if goal.relation != IntegerAffineRelation::LessEqual
        || !contradiction_claim(node_claim(plan.nodes.get(plan.conclusion)?))
    {
        return None;
    }
    let mut weights: Vec<BigInt> = Vec::with_capacity(plan.nodes.len());
    let mut negated = None;
    for node in &plan.nodes {
        crate::instrumentation::record_deterministic_work(1);
        let weight = match node {
            IntegerArithmeticNode::NegatedGoal { result } => {
                if negated.replace(result.clone()).is_some() {
                    return None;
                }
                BigInt::one()
            }
            IntegerArithmeticNode::Scale {
                source,
                coefficient,
                ..
            } => {
                let weight = weights.get(*source)?;
                if crate::instrumentation::deadline_exceeded_with_work(
                    (weight.bits() as usize + 1).saturating_mul(coefficient.bits() as usize + 1),
                ) {
                    return None;
                }
                weight * coefficient
            }
            IntegerArithmeticNode::Add { left, right, .. } => {
                weights.get(*left)? + weights.get(*right)?
            }
            IntegerArithmeticNode::EqualityToLessEqual {
                source, reverse, ..
            } => {
                let weight = weights.get(*source)?.clone();
                if *reverse { -weight } else { weight }
            }
            IntegerArithmeticNode::Premise { .. }
            | IntegerArithmeticNode::TypeRange { .. }
            | IntegerArithmeticNode::OperationBound { .. }
            | IntegerArithmeticNode::ExcludedTypeBound { .. }
            | IntegerArithmeticNode::Trivial { .. } => BigInt::zero(),
            _ => return None,
        };
        weights.push(weight);
    }
    if !weights.get(plan.conclusion)?.is_one() {
        return None;
    }
    let negated = negated?;
    let mut mapping = Vec::with_capacity(plan.nodes.len());
    let mut nodes = Vec::with_capacity(plan.nodes.len());
    for (index, node) in plan.nodes.iter().enumerate() {
        let mut result = node_claim(node).clone();
        for (atom, coefficient) in &negated.terms {
            if crate::instrumentation::deadline_exceeded_with_work(
                (coefficient.bits() as usize + 1)
                    .saturating_mul(weights[index].bits() as usize + 1),
            ) {
                return None;
            }
            *result.terms.entry(atom.clone()).or_default() -= coefficient * &weights[index];
        }
        result.terms.retain(|_, coefficient| !coefficient.is_zero());
        result.constant -= &negated.constant * &weights[index];
        let new_node = match node {
            IntegerArithmeticNode::NegatedGoal { .. } => {
                mapping.push(None);
                continue;
            }
            IntegerArithmeticNode::Scale {
                source,
                coefficient,
                ..
            } => {
                let Some(source) = mapping[*source] else {
                    mapping.push(None);
                    continue;
                };
                IntegerArithmeticNode::Scale {
                    source,
                    coefficient: coefficient.clone(),
                    result,
                }
            }
            IntegerArithmeticNode::Add { left, right, .. } => {
                match (mapping[*left], mapping[*right]) {
                    (Some(left), Some(right)) => IntegerArithmeticNode::Add {
                        left,
                        right,
                        result,
                    },
                    (left, right) => {
                        mapping.push(left.or(right));
                        continue;
                    }
                }
            }
            IntegerArithmeticNode::EqualityToLessEqual {
                source, reverse, ..
            } => {
                let Some(source) = mapping[*source] else {
                    mapping.push(None);
                    continue;
                };
                IntegerArithmeticNode::EqualityToLessEqual {
                    source,
                    reverse: *reverse,
                    result,
                }
            }
            other => other.clone(),
        };
        mapping.push(Some(nodes.len()));
        nodes.push(new_node);
    }
    let mut conclusion = mapping[plan.conclusion]?;
    let actual = node_claim(&nodes[conclusion]);
    if actual.terms != goal.terms || actual.relation != goal.relation {
        return None;
    }
    let slack = &actual.constant - &goal.constant;
    if slack.is_negative() {
        return None;
    }
    if !slack.is_zero() {
        let trivial = nodes.len();
        nodes.push(IntegerArithmeticNode::Trivial {
            result: IntegerAffineClaim {
                relation: IntegerAffineRelation::LessEqual,
                terms: BTreeMap::new(),
                constant: -slack,
            },
        });
        nodes.push(IntegerArithmeticNode::Add {
            left: conclusion,
            right: trivial,
            result: goal.clone(),
        });
        conclusion = nodes.len() - 1;
    }
    Some(IntegerArithmeticPlan { nodes, conclusion })
}

fn node_claim(node: &IntegerArithmeticNode) -> &IntegerAffineClaim {
    match node {
        IntegerArithmeticNode::Premise { result, .. }
        | IntegerArithmeticNode::Scale { result, .. }
        | IntegerArithmeticNode::Add { result, .. }
        | IntegerArithmeticNode::EqualityToLessEqual { result, .. }
        | IntegerArithmeticNode::EqualityFromBounds { result, .. }
        | IntegerArithmeticNode::Trivial { result }
        | IntegerArithmeticNode::NegatedGoal { result }
        | IntegerArithmeticNode::TypeRange { result, .. }
        | IntegerArithmeticNode::OperationBound { result, .. }
        | IntegerArithmeticNode::ExcludedTypeBound { result, .. }
        | IntegerArithmeticNode::StrictFromDisequal { result, .. } => result,
    }
}

fn contradiction_claim(claim: &IntegerAffineClaim) -> bool {
    claim.terms.is_empty()
        && match claim.relation {
            IntegerAffineRelation::LessEqual => claim.constant > BigInt::zero(),
            IntegerAffineRelation::Equal => !claim.constant.is_zero(),
        }
}

/// Restate one relation by explicitly proved identities of its operands.
/// There is no affine reasoning over facts hidden in `normalize using`:
/// all the algebra is in the two context-free identity goals.
fn transfer(target: &Comparison, fact: &Comparison) -> Vec<Step> {
    let (a, b) = target.sides();
    let (c, d) = fact.sides();
    let left = compare(a.clone(), true, c.clone());
    let right = compare(b.clone(), true, d.clone());
    let mut body = Vec::new();
    if a != c {
        body.push(computational_fact(left.clone()));
    }
    if b != d {
        body.push(computational_fact(right.clone()));
    }
    body.push(integer_application(
        if target.operator == Op::Equal {
            "equal_substitute"
        } else {
            "le_substitute"
        },
        vec![c, d, a, b],
        vec![fact.clone(), left, right],
    ));
    body
}

pub(super) fn observed_argument(expression: &SyntaxTerm) -> Option<SyntaxTerm> {
    match expression {
        SyntaxTerm::IntegerContext(value) => observed_argument(value),
        SyntaxTerm::Call { name, arguments } if name == "to_integer" && arguments.len() == 1 => {
            observed_argument(&arguments[0]).or_else(|| Some(arguments[0].clone()))
        }
        SyntaxTerm::At {
            selector,
            expression,
        } => Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(observed_argument(expression)?),
        }),
        SyntaxTerm::Old(expression) => {
            Some(SyntaxTerm::Old(Box::new(observed_argument(expression)?)))
        }
        SyntaxTerm::Let {
            name,
            click_type: Some(ClickType::Integer),
            value,
            body,
        } if matches!(body.as_ref(), SyntaxTerm::Binding(bound) if bound == name) => {
            observed_argument(value)
        }
        _ => None,
    }
}

/// A name for a computed word does not evaluate the computation again.
/// Descend only through operations actually written in the argument. A
/// state selector on the whole expression also selects its operands.
pub(super) fn written_arithmetic_operands(
    expression: &SyntaxTerm,
    format: MachineIntegerType,
    operation: crate::kernel::MachineBinaryOp,
) -> Option<[SyntaxTerm; 2]> {
    use crate::kernel::MachineBinaryOp as Binary;
    let mut selectors = Vec::new();
    let mut root = expression;
    let mut children = loop {
        match root {
            SyntaxTerm::Old(inner) => {
                selectors.push(None);
                root = inner;
            }
            SyntaxTerm::At {
                selector,
                expression,
            } => {
                selectors.push(Some(selector));
                root = expression;
            }
            SyntaxTerm::MachineContext(_, inner) => root = inner,
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::Cast(cast),
            } if cast.target_type == format.program_type() => root = operand,
            _ => {
                break match (operation, root) {
                    (Binary::Add, SyntaxTerm::Add(a, b))
                    | (Binary::Subtract, SyntaxTerm::Subtract(a, b))
                    | (Binary::Multiply, SyntaxTerm::Multiply(a, b))
                    | (Binary::Divide, SyntaxTerm::Divide(a, b))
                    | (Binary::Remainder, SyntaxTerm::Remainder(a, b)) => {
                        [(**a).clone(), (**b).clone()]
                    }
                    (Binary::Add, SyntaxTerm::ProgramExpression(ProgramExpression::Add(a, b)))
                    | (
                        Binary::Subtract,
                        SyntaxTerm::ProgramExpression(ProgramExpression::Subtract(a, b)),
                    )
                    | (
                        Binary::Multiply,
                        SyntaxTerm::ProgramExpression(ProgramExpression::Multiply(a, b)),
                    )
                    | (
                        Binary::Divide,
                        SyntaxTerm::ProgramExpression(ProgramExpression::Divide(a, b)),
                    )
                    | (
                        Binary::Remainder,
                        SyntaxTerm::ProgramExpression(ProgramExpression::Remainder(a, b)),
                    ) => [a, b].map(|part| SyntaxTerm::ProgramExpression((**part).clone())),
                    _ => return None,
                };
            }
        }
    };
    for selector in selectors.into_iter().rev() {
        children = children.map(|part| match selector {
            Some(selector) => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(part),
            },
            None => SyntaxTerm::Old(Box::new(part)),
        });
    }
    Some(children)
}

impl CitedPremise {
    /// Domain of the operation actually evaluated by this expression.
    /// A local holding a previous sum does not evaluate that sum again.
    pub(in crate::surface::proof) fn signed_sum_domain(
        operand: MachineOperandView<'_>,
        expression: &SyntaxTerm,
    ) -> Option<Self> {
        use crate::kernel::MachineBinaryOp::{Add, Subtract};
        let (format, Add | Subtract, _) = operand.binary()? else {
            return None;
        };
        if !crate::kernel::machine_integer::representation::files_definedness(format) {
            return None;
        }
        machine_domains(operand, None, Some(expression.clone())).next()
    }
}

/// A law can observe a load directly, or evaluate a signed expression
/// with its own range conditions. Only a direct load supplies an independent
/// read premise. A load inside a sum is checked when evaluating that sum,
/// and its producer can name a different memory version from the observation.
/// Native identities need only the outer condition.
pub(super) fn observed_domains<'a>(
    value: &'a crate::kernel::SharedMachineIntegerTerm,
    surface: &SyntaxTerm,
) -> impl Iterator<Item = CitedPremise> + 'a {
    machine_domains(
        MachineOperandView::Shared(value.written_producer()),
        Some(value.ty()),
        observed_argument(surface),
    )
}

fn machine_domains<'a>(
    operand: MachineOperandView<'a>,
    observation_type: Option<MachineIntegerType>,
    expression: Option<SyntaxTerm>,
) -> impl Iterator<Item = CitedPremise> + 'a {
    use crate::kernel::MachineBinaryOp as Binary;
    let mut pending = Vec::new();
    if let Some(expression) = expression {
        pending.push((operand, observation_type, expression));
    }
    std::iter::from_fn(move || {
        while let Some((operand, observation_type, expression)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(ty) = observation_type
                && let Some(domain) = CitedPremise::read_domain(operand, ty, &expression)
            {
                return Some(domain);
            }
            let binary = operand.binary();
            let Some(format) = binary
                .map(|(ty, ..)| ty)
                .or_else(|| operand.integer_conversion_destination())
            else {
                continue;
            };
            let expression = match expression {
                SyntaxTerm::CUnary {
                    operand,
                    op: CUnaryOp::Cast(cast),
                } if cast.target_type == format.program_type() => *operand,
                other => other,
            };
            let Some((_, operation, [left, right])) = binary else {
                // Only a written conversion owes the fit check. A variable
                // can hold the same word without converting it again.
                let mut root = &expression;
                while let SyntaxTerm::Old(inner)
                | SyntaxTerm::At {
                    expression: inner, ..
                }
                | SyntaxTerm::MachineContext(_, inner) = root
                {
                    root = inner;
                }
                if let SyntaxTerm::Call { name, .. } = root
                    && crate::surface::integer_conversions::integer_conversion_target(name)
                        .is_some_and(|target| target.to_kernel_type() == format.program_type())
                    && let Some((_, kernel)) =
                        crate::kernel::machine_integer::definedness::integer_conversion_domain(
                            operand,
                        )
                {
                    return Some(CitedPremise {
                        kernel,
                        spelling: SyntaxProposition::Defined { expression },
                    });
                }
                continue;
            };
            let Some([a, b]) = written_arithmetic_operands(&expression, format, operation) else {
                continue;
            };
            pending.extend([(right, None, b), (left, None, a)]);
            // A division or remainder can evaluate a partial argument
            // without being an operation whose exact result we bound.
            if !matches!(operation, Binary::Add | Binary::Subtract | Binary::Multiply)
                || !crate::kernel::machine_integer::representation::files_definedness(format)
            {
                continue;
            }
            return Some(CitedPremise {
                kernel: Proposition::signed_arithmetic_domain_views(format, operation, left, right),
                spelling: SyntaxProposition::Defined { expression },
            });
        }
        None
    })
}

/// Follow the actual theorem arguments, with their spellings alongside.
/// Only a partial operation contributes a domain. In particular, an
/// Integer sum or product cannot overflow. The theorem checker remains
/// responsible for every argument, including opaque calls and reads.
fn argument_domains(steps: &[Step]) -> Result<Vec<CitedPremise>, ClickError> {
    let mut pending = steps.iter().rev().collect::<Vec<_>>();
    let mut operands = Vec::new();
    while let Some(step) = pending.pop() {
        match step {
            Step::Apply { arguments, .. } => {
                operands.extend(
                    arguments
                        .iter()
                        .map(|argument| (argument.term.clone(), &argument.surface)),
                );
            }
            Step::Have(_, body) => pending.extend(body.iter().rev()),
            Step::Close | Step::Both(_) => {}
        }
    }
    operand_domains(operands)
}

/// Read obligations for the stated comparison and its selected premises.
/// The scope has already interpreted the target at the current program point.
pub(super) fn read_domains(
    goal: &Proposition,
    target: &SyntaxProposition,
    premises: &[CitedPremise],
) -> Result<Vec<CitedPremise>, ClickError> {
    let mut operands = Vec::new();
    for (kernel, spelling) in std::iter::once((goal, target)).chain(
        premises
            .iter()
            .map(|premise| (&premise.kernel, &premise.spelling)),
    ) {
        let Some(reading) = reading(kernel) else {
            continue;
        };
        let SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } = spelling
        else {
            continue;
        };
        let (left, right) = if matches!(
            operator,
            ComparisonOperator::GreaterEqual | ComparisonOperator::GreaterThan
        ) {
            (right, left)
        } else {
            (left, right)
        };
        operands.extend([(reading.left, left), (reading.right, right)]);
    }
    let mut domains = operand_domains(operands)?;
    domains.retain(|domain| matches!(domain.kernel, Proposition::MemoryReadDefined { .. }));
    Ok(domains)
}

pub(super) fn operand_domains(
    mut operands: Vec<(SharedIntegerTerm, &SyntaxTerm)>,
) -> Result<Vec<CitedPremise>, ClickError> {
    use KernelIntegerOperator as Arithmetic;
    let mut domains = Vec::new();
    let mut seen = std::collections::HashSet::new();
    operands.reverse();
    while let Some((term, surface)) = operands.pop() {
        check_verification_deadline()?;
        crate::instrumentation::record_deterministic_work(1);
        let domain = match (term.node(), surface) {
            (IntegerNode::Machine(value), _) => {
                for domain in observed_domains(&value, surface) {
                    check_verification_deadline()?;
                    if seen.insert(domain.kernel.clone()) {
                        domains.push(domain);
                    }
                }
                continue;
            }
            (_, SyntaxTerm::IntegerContext(body)) => {
                operands.push((term.clone(), body));
                None
            }
            (IntegerNode::Negate(child), SyntaxTerm::Negate(body)) => {
                operands.push((child, body));
                None
            }
            // An opaque function hides its body, but evaluates its arguments.
            // Match each written slot with its retained producer. Do not
            // mistake an argument holding a saved word for a fresh read.
            (
                IntegerNode::Application { arguments, .. },
                SyntaxTerm::Call {
                    arguments: written, ..
                },
            ) if arguments.len() == written.len() => {
                for (slot, spelling) in arguments.iter().zip(written) {
                    if let Some(child) = SharedIntegerTerm::from_operand(slot) {
                        operands.push((child, spelling));
                    } else {
                        let view = MachineOperandView::Shared(slot);
                        let word = view.written_argument_operand().unwrap_or(view);
                        for domain in machine_domains(word, None, Some(spelling.clone())) {
                            check_verification_deadline()?;
                            if seen.insert(domain.kernel.clone()) {
                                domains.push(domain);
                            }
                        }
                    }
                }
                None
            }
            (IntegerNode::Binary(Arithmetic::Add, a, b), SyntaxTerm::Add(left, right))
            | (
                IntegerNode::Binary(Arithmetic::Subtract, a, b),
                SyntaxTerm::Subtract(left, right),
            )
            | (
                IntegerNode::Binary(Arithmetic::Multiply, a, b),
                SyntaxTerm::Multiply(left, right),
            ) => {
                operands.extend([(b, right.as_ref()), (a, left.as_ref())]);
                None
            }
            (
                IntegerNode::Binary(
                    Arithmetic::TruncatingQuotient | Arithmetic::TruncatingRemainder,
                    a,
                    b,
                ),
                SyntaxTerm::Call { name, arguments },
            ) if matches!(
                name.as_str(),
                "truncating_quotient" | "truncating_remainder"
            ) && arguments.len() == 2 =>
            {
                operands.extend([(b.clone(), &arguments[1]), (a, &arguments[0])]);
                Some(
                    Comparison {
                        left: Operand {
                            term: b,
                            surface: arguments[1].clone(),
                        },
                        operator: Op::NotEqual,
                        right: zero(),
                    }
                    .cited(),
                )
            }
            _ => None,
        };
        if let Some(domain) = domain
            && seen.insert(domain.kernel.clone())
        {
            domains.push(domain);
        }
    }
    Ok(domains)
}

pub(super) fn run_scope<'a>(
    proof: &Proof<'a>,
    step: Step,
    domains: &[CitedPremise],
) -> Result<Proof<'a>, ClickError> {
    let driver = proof.driver();
    match step {
        Step::Have(target, steps) => {
            let mut scope = driver.open_have_kernel(target.kernel, target.spelling)?;
            if steps.is_empty()
                && !scope.is_complete()
                && !scope
                    .body()
                    .goal()
                    .is_some_and(crate::kernel::proof::fact_reasoning::computes_leaf)
            {
                scope = scope.driver().try_integer_algebra()?.ok_or_else(|| {
                    scope
                        .body()
                        .step_error("integer composition could not prove a local identity")
                })?;
            }
            for step in steps {
                if scope.is_complete() {
                    break;
                }
                let checked = run_scope(scope.body(), step, domains)?;
                scope = scope.driver().with_checked_body(checked);
            }
            if !scope.is_complete() {
                scope = scope.driver().apply_step(ProofStep::CloseByFact)?;
            }
            scope.join()
        }
        Step::Apply {
            law,
            arguments,
            mut premises,
        } => {
            let application = TheoremApplication {
                name: format!("click::integer::{law}"),
                arguments: arguments
                    .into_iter()
                    .map(|arg| arg.surface)
                    .collect::<Vec<_>>()
                    .into(),
            };
            for domain in domains {
                if !premises
                    .iter()
                    .any(|premise| premise.kernel == domain.kernel)
                {
                    premises.push(domain.clone());
                }
            }
            driver.apply_cited_planned_theorem(application, &premises)
        }
        Step::Close => driver.apply_step(ProofStep::CloseByFact),
        Step::Both(conjuncts) => {
            let close = || {
                Box::new(ProofCertificate::from_validated_steps(vec![
                    ProofStep::CloseByFact,
                ]))
            };
            driver.apply_step(ProofStep::Both {
                conjuncts,
                left_proof: close(),
                right_proof: close(),
            })
        }
    }
}

#[cfg(test)]
thread_local! {
    static LAST_FAILURE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Whether a definedness range bound is an established fact. The domain
/// query states its lower bound as `exact >= MIN`, while a proved bound
/// written `MIN <= exact` lowers to the reversed comparison; both are the
/// same fact, so either exact key counts.
fn range_bound_available(proof: &Proof<'_>, bound: &Proposition) -> bool {
    let facts = proof.facts();
    if facts.listed_premise_available(bound, &[], false) {
        return true;
    }
    let Some((operator, [left, right], truth)) = bound.written_integer_comparison() else {
        return false;
    };
    let reversed = match operator {
        Op::GreaterEqual => Op::LessEqual,
        Op::LessEqual => Op::GreaterEqual,
        _ => return false,
    };
    let reversed = Proposition::condition_is(reversed.written(right, left), truth);
    facts.listed_premise_available(&reversed, &[], false)
}

#[cfg(test)]
pub(super) fn note_refusal(message: impl Into<String>) {
    let message = message.into();
    LAST_FAILURE.with(|failure| *failure.borrow_mut() = Some(message));
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// Close an impossible branch by establishing the selected fact's
    /// opposite. Only the written comparison enters the algebra planner.
    pub(in crate::surface::proof) fn close_refuted_fact(
        proof: &Proof<'a>,
        fact: &CitedPremise,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("close_refuted_fact");
        if proof.facts().holds_false() {
            return proof.driver().apply_step(ProofStep::CloseByFact);
        }
        let driver = proof.driver();
        let scope = driver.open_have_kernel(
            crate::surface::proof::surface_lowering::lowered_negation(fact.kernel.clone()),
            SyntaxProposition::Not(Box::new(fact.spelling.clone())),
        )?;
        let proved =
            match attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))? {
                Some(closed) => closed,
                // The plan can reduce to a constant while its written
                // operands still contain products and anchored values.
                None => scope.driver().try_integer_algebra()?.ok_or_else(|| {
                    proof.step_error("could not prove the negation of the selected fact")
                })?,
            };
        let refuted = proved.join()?;
        refuted.driver().apply_step(ProofStep::CloseByFact)
    }

    /// Refute an equality with one listed constant bound. Keeping the
    /// substitution explicit also preserves machine observations in the bound.
    pub(super) fn try_interval_exclusion_using(
        input: &Proof<'a>,
        premises: &[(Proposition, SyntaxProposition)],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_interval_exclusion_using");
        let goal_spelling = input.goal_spelling();
        let Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::NotEqual,
            right,
        }) = goal_spelling.as_ref().and_then(canonical_surface)
        else {
            return Ok(None);
        };
        let Some((a, b)) = input
            .goal()
            .and_then(|goal| disequality_operands(goal).into_iter().next())
        else {
            return Ok(None);
        };
        let equality = Comparison {
            left: Operand {
                term: a.clone(),
                surface: left.clone(),
            },
            operator: Op::Equal,
            right: Operand {
                term: b.clone(),
                surface: right.clone(),
            },
        }
        .cited();
        let (term, surface_term, excluded) = match (a.as_constant(), b.as_constant()) {
            (None, Some(value)) => (&a, left, value),
            (Some(value), None) => (&b, right, value),
            _ => return Ok(None),
        };
        for (premise, surface) in premises {
            check_verification_deadline()?;
            let Some(Reading {
                left: lo,
                right: hi,
                equal: false,
                strict: false,
            }) = reading(premise)
            else {
                continue;
            };
            let Some((endpoint, lower)) = (if &hi == term {
                lo.as_constant().map(|value| (value, true))
            } else if &lo == term {
                hi.as_constant().map(|value| (value, false))
            } else {
                None
            }) else {
                continue;
            };
            if crate::instrumentation::deadline_exceeded_with_work(
                usize::try_from(endpoint.bits().saturating_add(excluded.bits()))
                    .unwrap_or(usize::MAX),
            ) {
                return Ok(None);
            }
            if (lower && excluded >= endpoint) || (!lower && excluded <= endpoint) {
                continue;
            }
            let term = Operand {
                term: term.clone(),
                surface: surface_term.clone(),
            };
            let endpoint = literal(endpoint);
            let excluded = literal(excluded);
            let (a, b, c, d) = if lower {
                (endpoint.clone(), term, endpoint, excluded)
            } else {
                (term, endpoint.clone(), excluded, endpoint)
            };
            let impossible = compare(c.clone(), false, d.clone()).cited();
            let substitution = Step::Apply {
                law: "le_substitute",
                arguments: vec![a.clone(), b.clone(), c.clone(), d.clone()],
                premises: vec![
                    CitedPremise {
                        kernel: premise.clone(),
                        spelling: surface.clone(),
                    },
                    compare(c, true, a).cited(),
                    compare(d, true, b).cited(),
                ],
            };
            let (proof, split, ids) = input.split_focused_if_kernel(equality.kernel.clone())?;
            let marker = proof.checkpoint();
            let equal_arm = proof.focus_branch(ids[0])?;
            let refuted = run_scope(
                &equal_arm,
                Step::Have(Box::new(impossible.clone()), vec![substitution]),
                &[],
            )?;
            let equal_done = Self::close_refuted_fact(&refuted, &impossible)?;
            let unequal_done = equal_done
                .focus_branch(ids[1])?
                .driver()
                .apply_step(ProofStep::CloseByFact)?;
            return unequal_done
                .join_focused_if(&marker, split, ids, equality.spelling)
                .map(Some);
        }
        Ok(None)
    }

    pub(in crate::surface::proof) fn apply_integer_composition(
        proof: &Proof<'a>,
        plan: &IntegerArithmeticPlan,
        pairs: &[(Proposition, SyntaxProposition)],
        surface_goal: &SyntaxProposition,
        ranges: &[SpelledBound],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_integer_composition");
        let Some(goal) = proof.goal() else {
            return Ok(None);
        };
        for (kernel, surface) in pairs {
            if normalizes_context_free(&Proposition::Not(Box::new(kernel.clone())))
                && let Some(closed) = attempt::candidate_outcome(Self::close_refuted_fact(
                    proof,
                    &CitedPremise {
                        kernel: kernel.clone(),
                        spelling: surface.clone(),
                    },
                ))?
            {
                return Ok(Some(closed));
            }
        }
        let observed_goal = observed_native_surface_comparison(goal, surface_goal);
        let goal_surface = canonical_surface(&observed_goal);
        // A resource or typed expression can introduce a scalar obligation
        // without a written comparison. Its ordinary proof concludes the
        // plan's named linear form directly, rather than inventing a source
        // comparison for that generated obligation.
        let claims = crate::kernel::proof::integer_arithmetic::integer_affine_claims(goal);
        let Some(expected) = claims
            .iter()
            .find(|claim| *claim == node_claim(&plan.nodes[plan.conclusion]))
            .or(claims.first())
            .cloned()
        else {
            return Ok(None);
        };
        let goal_reading = reading_matching(goal, &expected);
        let direct = direct_refutation(plan, &expected);
        let plan = direct.as_ref().unwrap_or(plan);
        let contradictory = contradiction_claim(node_claim(&plan.nodes[plan.conclusion]));
        if node_claim(&plan.nodes[plan.conclusion]) != &expected && !contradictory {
            #[cfg(test)]
            note_refusal(format!(
                "plan result {:?}, observed goal {:?}",
                node_claim(&plan.nodes[plan.conclusion]),
                expected
            ));
            return Ok(None);
        }
        let mut uses_negated_goal = false;
        let mut used = BTreeSet::new();
        let mut pending = vec![plan.conclusion];
        while let Some(index) = pending.pop() {
            if !used.insert(index) {
                continue;
            }
            let Some(node) = plan.nodes.get(index) else {
                return Ok(None);
            };
            match node {
                IntegerArithmeticNode::Premise { index, .. }
                | IntegerArithmeticNode::ExcludedTypeBound { index, .. } => {
                    if pairs.get(*index).is_none() {
                        return Ok(None);
                    }
                }
                IntegerArithmeticNode::Scale { source, .. }
                | IntegerArithmeticNode::EqualityToLessEqual { source, .. } => {
                    pending.push(*source)
                }
                IntegerArithmeticNode::Add { left, right, .. } => pending.extend([*left, *right]),
                IntegerArithmeticNode::EqualityFromBounds { lower, upper, .. } => {
                    pending.extend([*lower, *upper])
                }
                IntegerArithmeticNode::StrictFromDisequal {
                    bound, disequal, ..
                } => {
                    if pairs.get(*disequal).is_none() {
                        return Ok(None);
                    }
                    pending.push(*bound);
                }
                IntegerArithmeticNode::NegatedGoal { .. } => uses_negated_goal = true,

                _ => {}
            }
        }
        let owned_ranges;
        let ranges = if ranges.is_empty()
            && used.iter().any(|index| {
                matches!(
                    plan.nodes[*index],
                    IntegerArithmeticNode::TypeRange { .. }
                        | IntegerArithmeticNode::OperationBound { .. }
                        | IntegerArithmeticNode::ExcludedTypeBound { .. }
                )
            }) {
            let mut operands = ArithmeticOperands::new(proof);
            let mut spelled = operands
                .type_ranges(plan)
                .map_err(|_| proof.step_error("Integer type range has no source spelling"))?;
            let kernels = pairs
                .iter()
                .map(|(kernel, _)| kernel.clone())
                .collect::<Vec<_>>();
            spelled.extend(operands.derived_bounds(plan, &kernels).ok_or_else(|| {
                proof.step_error("Integer operation bound has no source spelling")
            })?);
            owned_ranges = spelled;
            owned_ranges.as_slice()
        } else {
            ranges
        };
        let mut atoms = Atoms::default();
        let mut nodes: BTreeMap<usize, Node> = BTreeMap::new();
        let mut steps = Vec::new();
        let native =
            goal_surface.is_some() && native_plan(plan, &used, uses_negated_goal, contradictory);
        for index in used {
            check_verification_deadline()?;
            if native {
                let Some((form, equal, (left, right), body)) =
                    native_node(plan, index, pairs, ranges, &nodes, &mut atoms)
                else {
                    return Ok(None);
                };
                let claim = compare(left, equal, right);
                // A premise used as written is already a fact.
                let written_premise = matches!(
                    &plan.nodes[index],
                    IntegerArithmeticNode::Premise { index: premise, .. }
                        if pairs[*premise].1 == claim.spelling()
                ) && matches!(body.as_slice(), [Step::Close]);
                if !written_premise {
                    steps.push(have(claim.clone(), body));
                }
                nodes.insert(
                    index,
                    Node {
                        form,
                        equal,
                        claim,
                        semantic: node_claim(&plan.nodes[index]).clone(),
                    },
                );
                continue;
            }
            let (form, equal, body) = match &plan.nodes[index] {
                IntegerArithmeticNode::Premise { index, result } => {
                    let (kernel, source) = &pairs[*index];
                    let observed = observed_native_surface_comparison(kernel, source);
                    let Some(relation) = reading_matching(kernel, result) else {
                        #[cfg(test)]
                        note_refusal(format!("unsupported observed source: {kernel:?}"));
                        return Ok(None);
                    };
                    let Some(canonical) = canonical_surface(&observed) else {
                        return Ok(None);
                    };
                    prepare_relation(relation, &canonical, source, &mut atoms)
                }
                IntegerArithmeticNode::NegatedGoal { .. } => {
                    let source = SyntaxProposition::Not(Box::new(surface_goal.clone()));
                    let kernel = Proposition::Not(Box::new(goal.clone()));
                    let observed = observed_native_surface_comparison(&kernel, &source);
                    let Some(relation) = reading_matching(&kernel, node_claim(&plan.nodes[index]))
                    else {
                        #[cfg(test)]
                        note_refusal(format!("unsupported observed source: {kernel:?}"));
                        return Ok(None);
                    };
                    let Some(canonical) = canonical_surface(&observed) else {
                        return Ok(None);
                    };
                    prepare_relation(relation, &canonical, &source, &mut atoms)
                }
                IntegerArithmeticNode::TypeRange { value, upper, .. }
                | IntegerArithmeticNode::OperationBound { value, upper, .. } => {
                    let kind =
                        if matches!(&plan.nodes[index], IntegerArithmeticNode::TypeRange { .. }) {
                            BoundSource::TypeRange
                        } else {
                            BoundSource::Operation
                        };
                    let Some(source) = spelled_bound(ranges, kind, value, *upper) else {
                        return Ok(None);
                    };
                    let Some(relation) =
                        reading_matching(&source.kernel, node_claim(&plan.nodes[index]))
                    else {
                        #[cfg(test)]
                        note_refusal(format!("unsupported observed source: {:?}", source.kernel));
                        return Ok(None);
                    };
                    let Some(canonical) = canonical_surface(&source.spelling) else {
                        return Ok(None);
                    };
                    let (form, equal, mut body) =
                        prepare_relation(relation, &canonical, &source.spelling, &mut atoms);
                    body.insert(0, Step::Have(Box::new(source), vec![Step::Close]));
                    (form, equal, body)
                }
                IntegerArithmeticNode::StrictFromDisequal {
                    bound, disequal, ..
                } => strict_node(proof, &nodes[bound], &pairs[*disequal], &mut atoms)?,
                IntegerArithmeticNode::ExcludedTypeBound { index: premise, .. } => {
                    let source = ranges
                        .iter()
                        .find(|(kind, ..)| *kind == BoundSource::Excluded(*premise))
                        .map(|(.., surface)| surface)
                        .ok_or_else(|| proof.step_error("excluded type bound has no spelling"))?;
                    let relation = reading(&source.kernel).expect("excluded bound is ordered");
                    let mut base_bound = relation.comparison(&source.spelling);
                    if let Some(min_plus_one) = relation.left.as_constant() {
                        base_bound.left = literal(&(min_plus_one - BigInt::one()));
                    } else {
                        let max =
                            relation.right.as_constant().expect("upper endpoint") + BigInt::one();
                        base_bound.right = literal(&max);
                    }
                    let base_kernel = base_bound.kernel();
                    let base_surface = base_bound.spelling();
                    let (form, equal, mut base_body) = prepare_relation(
                        reading(&base_kernel).unwrap(),
                        &base_surface,
                        &base_surface,
                        &mut atoms,
                    );
                    base_body.insert(0, have(base_bound, vec![Step::Close]));
                    let base_claim = compare(expression(&form, &atoms), false, zero());
                    let base = Node {
                        form,
                        equal,
                        claim: base_claim.clone(),
                        semantic: integer_affine_claim(&base_kernel).unwrap(),
                    };
                    let (form, equal, mut body) =
                        strict_node(proof, &base, &pairs[*premise], &mut atoms)?;
                    body.insert(0, have(base_claim, base_body));
                    (form, equal, body)
                }

                IntegerArithmeticNode::Scale {
                    source,
                    coefficient,
                    ..
                } => {
                    let source = &nodes[source];
                    let form = source.form.scaled(coefficient);
                    let factor = literal(coefficient);
                    let raw = multiply(expression(&source.form, &atoms), factor.clone());
                    let target = compare(expression(&form, &atoms), source.equal, zero());
                    let mut body = Vec::new();
                    let fact = if source.equal {
                        let fact = compare(raw, true, multiply(zero(), factor.clone()));
                        body.push(have(
                            fact.clone(),
                            vec![integer_application(
                                "equal_multiply",
                                vec![expression(&source.form, &atoms), zero(), factor.clone()],
                                vec![source.claim.clone()],
                            )],
                        ));
                        fact
                    } else {
                        let positive = compare(zero(), false, factor.clone());
                        body.push(computational_fact(positive.clone()));
                        let fact = compare(raw, false, multiply(zero(), factor.clone()));
                        body.push(have(
                            fact.clone(),
                            vec![integer_application(
                                "multiply_order_nonnegative",
                                vec![expression(&source.form, &atoms), zero(), factor],
                                vec![source.claim.clone(), positive],
                            )],
                        ));
                        fact
                    };
                    body.extend(transfer(&target, &fact));
                    (form, source.equal, body)
                }
                IntegerArithmeticNode::Add { left, right, .. } => {
                    let (left, right) = (&nodes[left], &nodes[right]);
                    let form = left.form.add(&right.form);
                    let raw = add(
                        expression(&left.form, &atoms),
                        expression(&right.form, &atoms),
                    );
                    let target = compare(expression(&form, &atoms), left.equal, zero());
                    let fact = compare(raw, left.equal, add(zero(), zero()));
                    let body = if left.equal {
                        vec![integer_application(
                            "equal_add",
                            vec![
                                expression(&left.form, &atoms),
                                zero(),
                                expression(&right.form, &atoms),
                                zero(),
                            ],
                            vec![left.claim.clone(), right.claim.clone()],
                        )]
                    } else {
                        vec![integer_application(
                            "add_le",
                            vec![
                                expression(&left.form, &atoms),
                                zero(),
                                expression(&right.form, &atoms),
                                zero(),
                            ],
                            vec![left.claim.clone(), right.claim.clone()],
                        )]
                    };
                    let mut body = vec![have(fact.clone(), body)];
                    body.extend(transfer(&target, &fact));
                    (form, left.equal, body)
                }
                IntegerArithmeticNode::EqualityToLessEqual {
                    source, reverse, ..
                } => {
                    let source = &nodes[source];
                    let form = source
                        .form
                        .scaled(&BigInt::from(if *reverse { -1 } else { 1 }));
                    let value = expression(&form, &atoms);
                    let equal = compare(value.clone(), true, zero());
                    let mut body = Vec::new();
                    if *reverse {
                        let source_value = expression(&source.form, &atoms);
                        // Keep the sign change additive. The law's conclusion
                        // has unary negation of Integer zero, which the literal
                        // spelling `-0` would lower to a constant.
                        let mut integer_zero = zero();
                        integer_zero.surface =
                            super::super::surface_synthesis::integer_typed_expression(
                                integer_zero.surface,
                            );
                        let fact =
                            compare(negate(source_value.clone()), true, negate(integer_zero));
                        body.push(have(
                            fact.clone(),
                            vec![integer_application(
                                "equal_negate",
                                vec![source_value, zero()],
                                vec![source.claim.clone()],
                            )],
                        ));
                        body.push(have(equal.clone(), transfer(&equal, &fact)));
                    }
                    body.push(integer_application(
                        "le_of_eq",
                        vec![value, zero()],
                        vec![equal],
                    ));
                    (form, false, body)
                }
                IntegerArithmeticNode::EqualityFromBounds { lower, upper, .. } => {
                    let (lower, upper) = (&nodes[lower], &nodes[upper]);
                    let form = lower.form.clone();
                    let value = expression(&form, &atoms);
                    let reflexive = compare(value.clone(), false, value.clone());
                    let fact = compare(
                        add(expression(&upper.form, &atoms), value.clone()),
                        false,
                        add(zero(), value.clone()),
                    );
                    let opposite = compare(zero(), false, value.clone());
                    let mut body = vec![
                        computational_fact(reflexive.clone()),
                        have(
                            fact.clone(),
                            vec![integer_application(
                                "add_le",
                                vec![
                                    expression(&upper.form, &atoms),
                                    zero(),
                                    value.clone(),
                                    value.clone(),
                                ],
                                vec![upper.claim.clone(), reflexive],
                            )],
                        ),
                    ];
                    body.push(have(opposite.clone(), transfer(&opposite, &fact)));
                    body.push(integer_application(
                        "le_antisymmetric",
                        vec![value, zero()],
                        vec![lower.claim.clone(), opposite],
                    ));
                    (form, true, body)
                }
                IntegerArithmeticNode::Trivial { result } => (
                    Form {
                        constant: result.constant.clone(),
                        ..Form::default()
                    },
                    result.relation == IntegerAffineRelation::Equal,
                    vec![Step::Close],
                ),
            };
            let claim = compare(expression(&form, &atoms), equal, zero());
            steps.push(have(claim.clone(), body));
            nodes.insert(
                index,
                Node {
                    form,
                    equal,
                    claim,
                    semantic: node_claim(&plan.nodes[index]).clone(),
                },
            );
        }
        // A native conclusion `left <= right` reaches the goal's written
        // order in one rearrangement below; it never passes through `F <= 0`.
        let conclusion = &nodes[&plan.conclusion];
        let refuted_fact = if contradictory {
            Some(conclusion.claim.clone().cited())
        } else if goal_surface.is_none() {
            let claim = conclusion.claim.clone().cited();
            steps.push(Step::Have(
                Box::new(CitedPremise {
                    kernel: negation(&claim.kernel),
                    spelling: SyntaxProposition::Not(Box::new(claim.spelling.clone())),
                }),
                vec![Step::Close],
            ));
            Some(claim)
        } else {
            let (Some(relation), Some(canonical)) = (goal_reading, goal_surface) else {
                return Ok(None);
            };
            let ordered = relation.comparison(&canonical);
            let mut non_strict = ordered.clone();
            if relation.strict {
                non_strict.left = add(non_strict.left, literal(&BigInt::one()));
                non_strict.operator = Op::LessEqual;
            }
            if native {
                let (left, right) = non_strict.sides();
                let (native_left, native_right) = conclusion.claim.sides();
                // The plan's conclusion and the goal have one affine form, so
                // their differences agree as an Integer identity. A conclusion
                // spelled as the goal is proved in place, not as a `have` of
                // the goal.
                // The two spellings can also lower to the exact same
                // proposition, for example when a cast makes the Integer
                // type explicit. The affine form alone would not suffice.
                if (&native_left, &native_right) == (&left, &right)
                    || (!relation.strict
                        && canonical == observed_goal
                        && &conclusion.claim.kernel() == goal)
                {
                    // A strict goal cites the non-strict claim, so keeps it.
                    if !relation.strict
                        && matches!(steps.last(), Some(Step::Have(claim, _))
                            if claim.kernel == conclusion.claim.kernel())
                        && let Some(Step::Have(_, body)) = steps.pop()
                    {
                        steps.extend(body);
                    }
                } else {
                    let identity = compare(
                        subtract(native_left.clone(), native_right.clone()),
                        true,
                        subtract(left.clone(), right.clone()),
                    );
                    // When each goal operand is spelled as the plan spells
                    // it, the identity is algebra over one set of spellings.
                    // Otherwise (an Integer `let`, or a value the plan's atom
                    // spells at another program point) the operands agree
                    // with the plan only through its form, so the identity
                    // passes through that form. The route follows from the
                    // spellings alone.
                    let plan_spelled = [&left, &right].into_iter().all(|operand| {
                        spelled_as_plan_atom(&operand.term, &operand.surface, &atoms)
                    });
                    let body = if plan_spelled {
                        Vec::new()
                    } else {
                        let value = expression(&conclusion.form, &atoms);
                        vec![
                            computational_fact(compare(
                                subtract(native_left.clone(), native_right.clone()),
                                true,
                                value.clone(),
                            )),
                            computational_fact(compare(
                                value,
                                true,
                                subtract(left.clone(), right.clone()),
                            )),
                            Step::Close,
                        ]
                    };
                    steps.push(have(identity.clone(), body));
                    steps.push(integer_application(
                        "le_rearrange",
                        vec![native_left, native_right, left, right],
                        vec![conclusion.claim.clone(), identity],
                    ));
                }
            } else {
                steps.extend(restore(&non_strict, conclusion, &atoms));
            }
            if relation.strict {
                let (left, right) = ordered.sides();
                steps.push(integer_application(
                    "lt_of_add_one_le",
                    vec![left, right],
                    vec![non_strict],
                ));
            }
            if uses_negated_goal {
                Some(CitedPremise {
                    kernel: goal.clone(),
                    spelling: surface_goal.clone(),
                })
            } else {
                // A native plan's steps conclude a goal written in its
                // canonical spelling themselves; another spelling, or a
                // difference-form restoration, keeps the closing bridge.
                if !native || &canonical != surface_goal {
                    steps = vec![have(ordered, steps), Step::Close];
                }
                None
            }
        };
        // A theorem still checks its arguments against explicit evidence.
        // Supply only domains of arguments used by the emitted laws.
        let mut prepared = proof.clone();
        let mut domains = Vec::new();
        let mut domain_proofs = Vec::new();
        for domain in argument_domains(&steps)? {
            let kernel = &domain.kernel;
            // A compound operand can owe its own domain. Keep its parent
            // only when the ordinary direct check establishes it.
            let query = (!domain_has_compound_operand(&domain.spelling))
                .then(|| crate::kernel::machine_integer::definedness::range_domain_query(kernel))
                .flatten();
            if query.is_none() && normalizes_context_free(kernel) {
                continue;
            }
            if prepared
                .facts()
                .listed_premise_available(kernel, &[], false)
            {
                domain_proofs.push(Step::Have(Box::new(domain.clone()), vec![Step::Close]));
            } else if let Some(query) = query {
                if let Proposition::And(left, right) = kernel
                    && query
                        .bounds()
                        .iter()
                        .all(|bound| range_bound_available(&prepared, bound))
                {
                    let conjuncts = [left, right]
                        .map(|bound| prepared.conjunct_goal_spelling(bound).map(Arc::new));
                    domain_proofs.push(Step::Have(
                        Box::new(domain.clone()),
                        vec![Step::Both(conjuncts)],
                    ));
                } else {
                    let scope = prepared
                        .driver()
                        .open_have_kernel(kernel.clone(), domain.spelling.clone())?;
                    let Some(closed) = scope.driver().try_signed_definedness_closure()? else {
                        continue;
                    };
                    prepared = closed.join()?;
                }
            } else if matches!(domain.spelling, SyntaxProposition::Defined { .. }) {
                let scope = prepared
                    .driver()
                    .open_have_kernel(kernel.clone(), domain.spelling.clone())?;
                let Some(closed) = scope.driver().try_direct_logical_closure()? else {
                    continue;
                };
                prepared = closed.join()?;
            } else {
                continue;
            }
            domains.push(domain);
        }
        let apply = |mut result: Proof<'a>, steps: Vec<Step>| -> Result<Proof<'a>, ClickError> {
            for step in steps {
                if result.focused_discharged() {
                    break;
                }
                let next = run_scope(&result, step, &domains);
                #[cfg(test)]
                if let Err(error) = &next {
                    LAST_FAILURE.with(|failure| {
                        *failure.borrow_mut() = Some(error.raw_summary().to_owned());
                    });
                }
                result = next?;
            }
            Ok(result)
        };
        let prepared = apply(prepared, domain_proofs)?;
        if prepared.focused_discharged() {
            return Ok(Some(prepared));
        }
        let finish = |branch: Proof<'a>| {
            if branch.focused_discharged() {
                return Ok(branch);
            }
            match &refuted_fact {
                Some(fact) => Self::close_refuted_fact(&branch, &fact),
                None => branch.driver().apply_step(ProofStep::CloseByFact),
            }
        };
        let result = if uses_negated_goal {
            let (proof, split, ids) = prepared.split_focused_if_kernel(goal.clone())?;
            let marker = proof.checkpoint();
            let positive = proof
                .focus_branch(ids[0])?
                .driver()
                .apply_step(ProofStep::CloseByFact)?;
            let negative = finish(apply(positive.focus_branch(ids[1])?, steps)?)?;
            negative.join_focused_if(&marker, split, ids, surface_goal.clone())?
        } else {
            finish(apply(prepared, steps)?)?
        };
        if !result.focused_discharged() {
            return Err(result.step_error("Integer composition did not close the written goal"));
        }
        Ok(Some(result))
    }
}

#[cfg(test)]
mod tests {
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };

    use super::*;
    use crate::kernel::{IntegerTerm, SpecIntegerExpression};
    use crate::surface::proof::pure_theorems::PureTheoremContext;

    #[test]
    fn domains_belong_to_partial_operations_in_the_law_arguments() {
        use crate::kernel::{MachineBinaryOp, MachineIntegerType, test_terms};
        let left = test_terms::int32_variable(1);
        let right = test_terms::int32_variable(2);
        let sum = test_terms::int32_add(left.clone(), right.clone());
        let format = MachineIntegerType::Int32;
        let term = IntegerTerm::from_machine(format, (&sum).into())
            .unwrap()
            .into();
        let observe = |expression| SyntaxTerm::Call {
            name: "to_integer".into(),
            arguments: vec![expression].into(),
        };
        let name = |name: &str| SyntaxTerm::Binding(name.into());
        let value = Operand {
            term,
            surface: observe(name("sum")),
        };
        // Reading a name that holds a sum does not compute that sum again.
        let alias = integer_application("le_of_eq", vec![value.clone(), value.clone()], vec![]);
        assert!(argument_domains(&[alias]).unwrap().is_empty());
        let expression = SyntaxTerm::Add(Box::new(name("a")), Box::new(name("b")));
        let operation = Operand {
            term: value.term,
            surface: observe(expression.clone()),
        };
        let total = add(operation.clone(), literal(&BigInt::one()));
        let step = integer_application(
            "add_le",
            vec![operation.clone(), total.clone(), operation, total],
            vec![],
        );
        let domains = argument_domains(&[step]).unwrap();
        assert_eq!(domains.len(), 1);
        assert_eq!(
            domains[0].kernel,
            Proposition::signed_arithmetic_domain_views(
                format,
                MachineBinaryOp::Add,
                (&left).into(),
                (&right).into()
            )
        );
        assert_eq!(
            domains[0].spelling,
            SyntaxProposition::Defined { expression }
        );
    }

    #[test]
    fn a_call_argument_owes_only_the_operations_it_evaluates() {
        use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, test_terms};
        let x = test_terms::int32_variable(1);
        let one = test_terms::int32_literal(1);
        let format = MachineIntegerType::Int32;
        let residue = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Remainder,
            [
                test_terms::int32_add(x.clone(), one.clone()),
                test_terms::int32_literal(2),
            ],
        );
        let call = KernelTerm::fixture_call(KernelType::Integer, "f".into(), vec![residue]);
        let argument = |input| Operand {
            term: SharedIntegerTerm::from_operand(&call).unwrap(),
            surface: SyntaxTerm::Call {
                name: "f".into(),
                arguments: vec![SyntaxTerm::Remainder(
                    Box::new(input),
                    Box::new(SyntaxTerm::IntegerLiteral("2".into())),
                )]
                .into(),
            },
        };
        let saved = argument(SyntaxTerm::Binding("saved".into()));
        let add = SyntaxTerm::Add(
            Box::new(SyntaxTerm::Binding("x".into())),
            Box::new(SyntaxTerm::IntegerLiteral("1".into())),
        );
        let written = argument(add.clone());
        let domains =
            |args| argument_domains(&[integer_application("le_of_eq", args, vec![])]).unwrap();
        assert!(domains(vec![saved.clone(), saved]).is_empty());
        let both = domains(vec![written.clone(), written]);
        assert_eq!(both.len(), 1);
        assert_eq!(
            both[0].spelling,
            SyntaxProposition::Defined { expression: add }
        );
        assert_eq!(
            both[0].kernel,
            Proposition::signed_arithmetic_domain_views(
                format,
                MachineBinaryOp::Add,
                (&x).into(),
                (&one).into()
            )
        );
    }

    #[test]
    fn a_nested_signed_argument_needs_both_operations_but_a_saved_operand_does_not() {
        use crate::kernel::{MachineBinaryOp, MachineIntegerType, test_terms};
        let a = test_terms::int32_variable(1);
        let b = test_terms::int32_variable(2);
        let inner = test_terms::int32_subtract(a.clone(), b.clone());
        let outer = test_terms::int32_subtract(inner.clone(), b.clone());
        let format = MachineIntegerType::Int32;
        let term: SharedIntegerTerm = IntegerTerm::from_machine(format, (&outer).into())
            .unwrap()
            .into();
        let name = |s: &str| SyntaxTerm::Binding(s.into());
        let minus_b = |x| SyntaxTerm::Subtract(Box::new(x), Box::new(name("b")));
        let observe = |x| Operand {
            term: term.clone(),
            surface: SyntaxTerm::Old(Box::new(SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![minus_b(x)].into(),
            })),
        };
        let operand = minus_b(name("a"));
        let saved = observe(name("saved"));
        let written = observe(operand.clone());
        let domains =
            |args| argument_domains(&[integer_application("le_of_eq", args, vec![])]).unwrap();
        let saved_only = domains(vec![saved.clone()]);
        assert_eq!(saved_only.len(), 1);
        let both = domains(vec![saved, written.clone(), written]);
        assert_eq!(both.len(), 2);
        assert_eq!(both[0].kernel, saved_only[0].kernel);
        assert_eq!(
            both[1].kernel,
            Proposition::signed_arithmetic_domain_views(
                format,
                MachineBinaryOp::Subtract,
                (&a).into(),
                (&b).into()
            )
        );
        assert_eq!(
            both[1].spelling,
            SyntaxProposition::Defined {
                expression: SyntaxTerm::Old(Box::new(operand))
            }
        );
    }

    #[test]
    fn read_domain_keeps_the_selected_point_and_cell_type() {
        use crate::kernel::{
            Address, LoadKind, ProgramPoint, SymbolicMemory, intern_memory, test_terms,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
        let pointer = Address::symbolic(Variable(71_231));
        let format = MachineIntegerType::UInt64;
        let read =
            test_terms::machine_read(format, point.clone(), pointer.clone(), LoadKind::Bits64);
        let operand = MachineOperandView::Shared(&read);
        let name = SyntaxTerm::Binding("p".into());
        assert!(CitedPremise::read_domain(operand, format, &name).is_none());
        let expression = SyntaxTerm::Old(Box::new(SyntaxTerm::CUnary {
            op: CUnaryOp::Load,
            operand: Box::new(name),
        }));
        let domain = CitedPremise::read_domain(operand, format, &expression).unwrap();
        assert_eq!(
            domain.kernel,
            Proposition::MemoryReadDefined {
                at: point.id(),
                memory: point.seen_memory().as_ref().clone(),
                point: point.path_link().clone(),
                pointer,
                value_type: crate::kernel::ProgramType::UInt64,
            }
        );
        assert_eq!(domain.spelling, SyntaxProposition::Defined { expression });
    }

    #[test]
    fn only_a_directly_observed_load_is_a_separate_read_premise() {
        use crate::kernel::{
            Address, KernelTerm, MachineBinaryOp, ProgramPoint, SymbolicMemory, intern_memory,
            test_terms,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
        let load = test_terms::int32_read(point, Address::symbolic(Variable(71_232)));
        let amount = test_terms::int32_variable(2);
        let sum = test_terms::int32_add(load.clone(), amount.clone());
        let format = MachineIntegerType::Int32;
        let read = SyntaxTerm::Old(Box::new(SyntaxTerm::CUnary {
            op: CUnaryOp::Load,
            operand: Box::new(SyntaxTerm::Binding("p".into())),
        }));
        let add = SyntaxTerm::Add(
            Box::new(read.clone()),
            Box::new(SyntaxTerm::Binding("amount".into())),
        );
        let observe = |value: &KernelTerm, expression| Operand {
            term: IntegerTerm::from_machine(format, value.into())
                .unwrap()
                .into(),
            surface: SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![expression].into(),
            },
        };
        let domains = |a, b| {
            argument_domains(&[integer_application("le_of_eq", vec![a, b], vec![])]).unwrap()
        };
        let sum = observe(&sum, add);
        let nested = domains(sum.clone(), sum.clone());
        assert_eq!(nested.len(), 1);
        assert_eq!(
            nested[0].kernel,
            Proposition::signed_arithmetic_domain_views(
                format,
                MachineBinaryOp::Add,
                (&load).into(),
                (&amount).into()
            )
        );
        let direct = domains(sum, observe(&load, read.clone()));
        assert_eq!(direct.len(), 2);
        assert!(matches!(
            direct[1].kernel,
            Proposition::MemoryReadDefined { .. }
        ));
        assert_eq!(
            direct[1].spelling,
            SyntaxProposition::Defined { expression: read }
        );
    }

    #[test]
    fn quotient_and_remainder_share_the_nonzero_divisor() {
        let x: SharedIntegerTerm = IntegerTerm::Variable(Variable(1)).into();
        let y: SharedIntegerTerm = IntegerTerm::Variable(Variable(2)).into();
        let call = |name: &str, term: IntegerTerm| Operand {
            term: term.into(),
            surface: SyntaxTerm::Call {
                name: name.into(),
                arguments: vec![
                    SyntaxTerm::Binding("x".into()),
                    SyntaxTerm::Binding("y".into()),
                ]
                .into(),
            },
        };
        let step = integer_application(
            "le_of_eq",
            vec![
                call(
                    "truncating_quotient",
                    IntegerTerm::TruncatingQuotient(x.clone(), y.clone()),
                ),
                call(
                    "truncating_remainder",
                    IntegerTerm::TruncatingRemainder(x, y.clone()),
                ),
            ],
            vec![],
        );
        let domains = argument_domains(&[step]).unwrap();
        assert_eq!(domains.len(), 1);
        assert_eq!(
            domains[0].kernel,
            Proposition::condition_is(Op::NotEqual.written(y, zero().term), true)
        );
    }

    pub(super) fn shared_plan(
        depth: usize,
        ambient: usize,
        related: bool,
    ) -> (usize, usize, usize) {
        let x: SharedIntegerTerm = IntegerTerm::Variable(Variable(871_001)).into();
        let y: SharedIntegerTerm = IntegerTerm::Variable(Variable(871_002)).into();
        let z: SharedIntegerTerm = IntegerTerm::Variable(Variable(871_003)).into();
        let premise = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(x.clone(), y.clone()),
            true,
        );
        let surface = comparison_spelling(
            SyntaxTerm::Binding("x".into()),
            Op::LessEqual,
            SyntaxTerm::Binding("y".into()),
        );
        let mut context = PureTheoremContext {
            diagnostic_names: Default::default(),
            declaration_bindings: BTreeMap::new(),
            let_definitions: Vec::new(),
            point: crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()),
            values: ProgramValueBindings::new(),
            integer_values: PersistentBinderMap::default(),
            array_refs: BTreeMap::new(),
            requires: vec![premise.clone()],
            surface_requirements: SurfacePropositionMap::default(),
            native_parameter_types: Default::default(),
        };
        for (name, term) in [("x", &x), ("y", &y), ("z", &z)] {
            context.integer_values = context
                .integer_values
                .with_inserted(name, SpecIntegerExpression::Term((*term).clone().into()));
        }
        for index in 1..=ambient {
            context.requires.push(Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::LessEqual.written(
                    if related { x.clone() } else { z.clone() },
                    if related {
                        IntegerTerm::add(
                            IntegerTerm::Variable(y.as_variable().unwrap()),
                            IntegerTerm::constant_i64(index as i64),
                        )
                        .into()
                    } else {
                        IntegerTerm::constant_i64(index as i64).into()
                    },
                ),
                true,
            ));
        }
        let mut claim = integer_affine_claim(&premise).unwrap();
        let mut nodes = vec![IntegerArithmeticNode::Premise {
            index: 0,
            result: claim.clone(),
        }];
        for source in 0..depth {
            for coefficient in claim.terms.values_mut() {
                *coefficient *= 2;
            }
            claim.constant *= 2;
            nodes.push(IntegerArithmeticNode::Add {
                left: source,
                right: source,
                result: claim.clone(),
            });
        }
        let factor = BigInt::one() << depth;
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(
                IntegerTerm::multiply(
                    IntegerTerm::Constant(factor.clone()),
                    IntegerTerm::Variable(x.as_variable().unwrap()),
                )
                .into(),
                IntegerTerm::multiply(
                    IntegerTerm::Constant(factor.clone()),
                    IntegerTerm::Variable(y.as_variable().unwrap()),
                )
                .into(),
            ),
            true,
        );
        let scaled = |name: &str| {
            SyntaxTerm::Multiply(
                Box::new(literal_spelling(&factor)),
                Box::new(SyntaxTerm::Binding(name.into())),
            )
        };
        let surface_goal = comparison_spelling(scaled("x"), Op::LessEqual, scaled("y"));
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let file = crate::surface::parse("").unwrap();
        let definitions = proof_theorem_definitions(&file).unwrap();
        let theorems = TheoremEnvironment::new(&definitions);
        let root = Proof::for_pure_surface_goal(
            crate::surface::ClaimId::test("composition sharing"),
            &context.requires,
            goal,
            surface_goal.clone(),
            &context,
            SpecDefinitions::new(&predicates, &functions),
            &theorems,
        );
        let plan = IntegerArithmeticPlan {
            nodes,
            conclusion: depth,
        };
        let ((result, work), lowerings) =
            crate::surface::proof::surface_lowering::count_lowerings(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    crate::surface::proof::ProofSearch::apply_integer_composition(
                        &root,
                        &plan,
                        &[(premise, surface)],
                        &surface_goal,
                        &[],
                    )
                })
            });
        assert_eq!(
            lowerings, 0,
            "Integer proof construction receives typed inputs"
        );
        let result = result
            .unwrap_or_else(|error| panic!("{}", error.message()))
            .expect("the shared plan is supported");
        assert!(result.is_complete());
        let certificate = result.certificate();
        let printed = format!("{:?}", certificate.steps());
        assert!(!printed.contains("ArithmeticCertificate"));
        (work, printed.len(), certificate.steps().len())
    }

    #[cfg(not(feature = "fast-gate"))]
    /// Composes the chain `x0 + 0 == x1`, `x1 + 1 == x2`, ... of `links`
    /// premises into `x0 + c == x{links}`, one `Add` node per link, beside
    /// `ambient` bounds on an unrelated value. Equalities keep every node in
    /// the difference form. Returns the composition's work and the length
    /// of its printed proof.
    pub(super) fn chain_plan(links: usize, ambient: usize) -> (usize, usize) {
        let relate = |operator: crate::kernel::IntegerComparisonOperator,
                      left: IntegerTerm,
                      right: IntegerTerm| {
            Proposition::condition_is(operator.written(left.into(), right.into()), true)
        };
        let eq = |left, right| relate(crate::kernel::IntegerComparisonOperator::Equal, left, right);
        let values = (0..=links)
            .map(|index| IntegerTerm::Variable(Variable(872_000 + index as u64)))
            .collect::<Vec<_>>();
        let name = |index: usize| SyntaxTerm::Binding(format!("x{index}"));
        let unrelated = IntegerTerm::Variable(Variable(871_999));
        let mut pairs = Vec::new();
        for index in 0..links {
            let offset = BigInt::from(index);
            pairs.push((
                eq(
                    // Preserve the written first link, including its `+ 0`.
                    // The simplifying constructor would give the fixture
                    // different kernel and surface premises.
                    IntegerTerm::Add(
                        values[index].clone().into(),
                        IntegerTerm::Constant(offset.clone()).into(),
                    ),
                    values[index + 1].clone(),
                ),
                comparison_spelling(
                    SyntaxTerm::Add(Box::new(name(index)), Box::new(literal_spelling(&offset))),
                    Op::Equal,
                    name(index + 1),
                ),
            ));
        }
        let mut context = PureTheoremContext {
            diagnostic_names: Default::default(),
            declaration_bindings: BTreeMap::new(),
            let_definitions: Vec::new(),
            point: crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()),
            values: ProgramValueBindings::new(),
            integer_values: PersistentBinderMap::default(),
            array_refs: BTreeMap::new(),
            requires: pairs.iter().map(|(premise, _)| premise.clone()).collect(),
            surface_requirements: SurfacePropositionMap::default(),
            native_parameter_types: Default::default(),
        };
        for (index, value) in values.iter().enumerate() {
            context.integer_values = context.integer_values.with_inserted(
                format!("x{index}"),
                SpecIntegerExpression::Term(value.clone().into()),
            );
        }
        context.integer_values = context
            .integer_values
            .with_inserted("z", SpecIntegerExpression::Term(unrelated.clone().into()));
        for index in 1..=ambient {
            context.requires.push(relate(
                crate::kernel::IntegerComparisonOperator::LessEqual,
                unrelated.clone(),
                IntegerTerm::constant_i64(index as i64),
            ));
        }
        // Node `links + j - 1` composes links `0..=j`: `x0 + c_j == x{j+1}`.
        let composed = |last: usize| {
            let total = BigInt::from(last * (last + 1) / 2);
            eq(
                IntegerTerm::add(values[0].clone(), IntegerTerm::Constant(total)),
                values[last + 1].clone(),
            )
        };
        let mut nodes = pairs
            .iter()
            .enumerate()
            .map(|(index, (premise, _))| IntegerArithmeticNode::Premise {
                index,
                result: integer_affine_claim(premise).unwrap(),
            })
            .collect::<Vec<_>>();
        for last in 1..links {
            let left = if last == 1 { 0 } else { nodes.len() - 1 };
            nodes.push(IntegerArithmeticNode::Add {
                left,
                right: last,
                result: integer_affine_claim(&composed(last)).unwrap(),
            });
        }
        let total = BigInt::from((links - 1) * links / 2);
        let goal = composed(links - 1);
        let surface_goal = comparison_spelling(
            SyntaxTerm::Add(Box::new(name(0)), Box::new(literal_spelling(&total))),
            Op::Equal,
            name(links),
        );
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let file = crate::surface::parse("").unwrap();
        let definitions = proof_theorem_definitions(&file).unwrap();
        let theorems = TheoremEnvironment::new(&definitions);
        let root = Proof::for_pure_surface_goal(
            crate::surface::ClaimId::test("composed chain"),
            &context.requires,
            goal,
            surface_goal.clone(),
            &context,
            SpecDefinitions::new(&predicates, &functions),
            &theorems,
        );
        let plan = IntegerArithmeticPlan {
            conclusion: nodes.len() - 1,
            nodes,
        };
        let ((result, work), lowerings) =
            crate::surface::proof::surface_lowering::count_lowerings(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    crate::surface::proof::ProofSearch::apply_integer_composition(
                        &root,
                        &plan,
                        &pairs,
                        &surface_goal,
                        &[],
                    )
                })
            });
        assert_eq!(
            lowerings, 0,
            "Integer proof construction receives typed inputs"
        );
        let result = result
            .unwrap_or_else(|error| panic!("{links} links: {}", error.message()))
            .unwrap_or_else(|| panic!("{links} links: the chain plan is supported"));
        assert!(result.is_complete());
        (work, format!("{:?}", result.certificate().steps()).len())
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: shared-plan construction takes 0.6s in parallel"]
    fn integer_composition_shared_plan_constructs_each_node_once() {
        let (_, _, steps) = shared_plan(2, 0, false);
        assert!(
            steps <= 2 + 8,
            "shared derivations became nested proof copies: {steps}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn integer_composition_keeps_algebraic_arguments_and_integer_aliases() {
        let source = r#"
            function weight(xs: List<int32>) -> Integer { 0 }
            theorem composition(xs: List<int32>) {
                requires weight(xs) >= 0;
                ensures (let value: Integer = weight(xs) + 1; value) >= 0 by {
                    deduce(weight(xs) >= 0);
                }
            }
        "#;
        let expanded = expand_c_claim_source_by_label(
            source,
            &[],
            &crate::surface::claim_labels::claim(
                source,
                &[],
                "ensures (let value: Integer = weight(xs) + 1; value) >= 0 by {",
            ),
        )
        .unwrap_or_else(|error| panic!("{}", error.message()));
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
    }

    #[cfg(not(feature = "fast-gate"))]
    #[test]
    #[ignore = "nightly: 0.88s in the parallel gate"]
    fn integer_composition_weakens_a_literal_bound_by_transitivity() {
        let source = r#"theorem chain(x: Integer, y: Integer) {
    requires x < y;
    requires y <= 2;
    ensures x + 1 <= 3 by { deduce(y <= 2, x < y); }
}"#;
        let label = crate::surface::claim_labels::claim(source, &[], "ensures x + 1 <= 3 by");
        let expanded = expand_c_claim_source_by_label(source, &[], &label).unwrap();
        assert!(expanded.contains("integer::add_one_le_of_lt"), "{expanded}");
        assert_eq!(
            expanded.matches("integer::le_trans(").count(),
            2,
            "{expanded}"
        );
        assert!(!expanded.contains("integer::le_rearrange"), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();
    }

    macro_rules! composition_case {
        ($(#[$meta:meta])* $name:ident, $parameters:literal, $requirements:literal, $goal:literal) => {
            #[test]
            $(#[$meta])*
            fn $name() {
                let source = format!(
                    "theorem composition({}) {{ {} ensures {} by {{ deduce({}); }} }}",
                    $parameters,
                    $requirements,
                    $goal,
                    $requirements.replace("requires ", "").trim_end_matches(';').replace(';', ",")
                );
                let expanded =
                    expand_c_claim_source_by_label(&source, &[], &crate::surface::claim_labels::claim(&source, &[], &format!("ensures {} by {{", $goal)))
                        .unwrap_or_else(|error| panic!("{}", error.message()));
                assert!(!expanded.contains("normalize("), "{expanded}");
                assert!(!expanded.contains("solve("), "{expanded}");
                without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                    .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
            }
        };
    }
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_strict_premise,
        "x: Integer, y: Integer",
        "requires x < y;",
        "2 * x + 2 <= 2 * y"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_strict_goal,
        "x: Integer, y: Integer",
        "requires x + 1 <= y;",
        "x < y"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_negative_premise,
        "x: Integer",
        "requires not (x <= 3);",
        "4 <= x"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_strict_disequality,
        "x: Integer, y: Integer",
        "requires x <= y; requires x != y;",
        "x < y"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_refutation_chain,
        "a: Integer, b: Integer, c: Integer, d: Integer, e: Integer",
        "requires a <= b; requires b <= c; requires c <= d; requires d <= e;",
        "a <= e"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_rounding,
        "x: Integer",
        "requires 2 * x <= 5;",
        "x <= 2"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_native_bridge,
        "x: uint64",
        "requires x <= 5u64;",
        "2 * to_integer(x) <= 10"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_intrinsic_range,
        "x: int64",
        "",
        "-9223372036854775808 <= to_integer(x)"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_intrinsic_quotient,
        "x: uint64",
        "",
        "4 * to_integer(x / 4u64) <= to_integer(x)"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: complete arithmetic migration expansion and replay"]
        integer_migration_excluded_endpoint,
        "x: uint64",
        "requires x != 0u64;",
        "0u64 < x"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: minimal scaled-bound expansion and replay took 2.1s in parallel"]
        integer_composition_single_scaled_bound,
        "x: Integer",
        "requires x <= 3;",
        "2 * x <= 6"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay take 0.6s in parallel"]
        integer_composition_scaled_sum,
        "x: Integer, y: Integer",
        "requires x <= 3; requires y <= 4;",
        "2 * x + 3 * y <= 18"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
        integer_composition_three_bounds,
        "x: Integer, y: Integer, z: Integer",
        "requires x <= 3; requires y <= 4; requires z <= 5;",
        "2 * x + 3 * y + z <= 23"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
        integer_composition_equality_direction,
        "x: Integer, y: Integer",
        "requires x == y + 1; requires y <= 5;",
        "x <= 6"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
        integer_composition_antisymmetry,
        "x: Integer, y: Integer",
        "requires x <= y; requires y <= x;",
        "x == y"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
        integer_composition_negative_equality_scale,
        "x: Integer, y: Integer",
        "requires x == y + 1;",
        "-2 * x + 2 * y == -2"
    );
    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
        integer_composition_equality_sum,
        "x: Integer, y: Integer",
        "requires x == 2; requires y == 3;",
        "x + y == 5"
    );

    composition_case!(
        #[cfg(not(feature = "fast-gate"))]
        #[ignore = "nightly: ordinary expansion and replay"]
        integer_composition_greater_equal_spelling,
        "x: Integer",
        "requires x >= 3;",
        "2 * x >= 6"
    );

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: wide default expansion and replay"]
    fn integer_composition_wide_constant_keeps_integer_context_after_expansion() {
        let source = "theorem composition(z: Integer) { requires 0 <= z; requires z <= 4000; ensures z <= 18446744073709551615 by { close(); } }";
        let expanded = crate::surface::claim_labels::expand_claim(source, &[], "ensures");
        without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: two composed branches and replay"]
    fn integer_composition_closes_its_focused_conjunction_branch() {
        let source = "theorem composition(x: Integer) { requires x <= 3; ensures 2 * x <= 6 and 3 * x <= 9 by { all { 2 * x <= 6 => { deduce(x <= 3); } 3 * x <= 9 => { deduce(x <= 3); } } } }";
        let expanded = crate::surface::claim_labels::expand_claim(source, &[], "ensures");
        without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
    fn integer_composition_unrestricted_solve_uses_the_same_ordinary_emitter() {
        let source = "theorem composition(x: Integer, y: Integer) { requires x <= 3; requires y <= 4; ensures 2 * x + 3 * y <= 18 by { close(); } }";
        let expanded = crate::surface::claim_labels::expand_claim(source, &[], "ensures");
        assert!(!expanded.contains("normalize("), "{expanded}");
        assert!(!expanded.contains("solve("), "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: ordinary expansion and replay take 0.6–0.8s in parallel"]
    fn integer_composition_preserves_original_alias_and_nonlinear_operand_spellings() {
        for source in [
            "theorem composition(x: Integer, y: Integer) { let z: Integer = x + y; requires z <= 3; ensures 2 * z <= 6 by { deduce(z <= 3); } }",
            "theorem composition(x: Integer, y: Integer) { requires x * y <= 3; ensures 2 * (x * y) <= 6 by { deduce(x * y <= 3); } }",
        ] {
            let expanded = crate::surface::claim_labels::expand_claim(source, &[], "ensures");
            assert!(!expanded.contains("normalize("), "{expanded}");
            without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.4s in the parallel gate"]
    fn an_argument_domain_cites_its_established_bounds_once() {
        // `defined(hi - 1)` asks for `to_integer(hi) - 1 >= -2147483648`;
        // the composition proved it as `-2147483648 <= ...`. The domain
        // cites that fact instead of deriving the bound again. Its other
        // spellings, `defined((hi - 1) as int32)` and `old(...)`, are the
        // same fact here and are not proved again.
        let source = "theorem domain(lo: int32, hi: int32) { requires 0 <= lo; requires lo < hi; requires hi <= 1073741823; ensures 0 <= to_integer(hi - 1) by { close(); } }";
        let expanded = expand_c_claim_source_by_label(
            source,
            &[],
            &crate::surface::claim_labels::claim(source, &[], "ensures"),
        )
        .unwrap_or_else(|error| panic!("{}", error.report()));
        let (_, domain) = expanded
            .split_once("have defined((hi - 1)) by {")
            .unwrap_or_else(|| panic!("{expanded}"));
        let domain = domain.split("have ").next().unwrap();
        assert!(domain.contains(">= -2147483648 => {"), "{expanded}");
        assert!(
            !expanded.contains("have -2147483648 <= (to_integer(hi) - to_integer(1))"),
            "{expanded}"
        );
        assert_eq!(expanded.matches("have defined(").count(), 1, "{expanded}");
        without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .unwrap_or_else(|error| panic!("{}\n{expanded}", error.report()));
    }

    #[test]
    fn integer_composition_does_not_use_an_unlisted_bound() {
        let source = "theorem composition(x: Integer, y: Integer) { requires x <= 3; requires y <= 4; ensures 2 * x + 3 * y <= 18 by { deduce(x <= 3); } }";
        assert!(verify_c_sources(source, &[]).is_err());
    }

    #[test]
    fn integer_scaling_is_decided_by_the_computed_leaf_without_search() {
        // Literal coefficients distribute in close()'s computed leaf, so the
        // written proof is already explicit: it checks with search disabled.
        let source = "theorem identity(x: Integer, y: Integer) { ensures 3 * (x - y) == x + x + x - 3 * y by { close(); } }";
        verify_c_sources(source, &[]).unwrap();
        crate::surface::without_proof_search_for_claim(
            &crate::surface::claim_labels::claim(source, &[], "ensures"),
            || verify_c_sources(source, &[]).map_err(|error| error.report()),
        )
        .expect("the computed leaf decides the identity without search");
        for source in [
            "theorem wrong(x: Integer) { ensures 2 * x == x + x + 1 by { close(); } }",
            "theorem ignores_facts(x: Integer) { requires x == 0; ensures 2 * x == 3 * x by { deduce(); } }",
        ] {
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
    }

    /// A form lists its atoms in plan order, whatever order their terms were
    /// interned in: another live verification may intern either term first.
    #[test]
    fn a_form_lists_atoms_in_plan_order_not_interning_order() {
        let render = |x_first: bool| {
            let (x, y) = (Variable(871_101), Variable(871_102));
            let (x, y) = if x_first {
                let x: SharedIntegerTerm = IntegerTerm::Variable(x).into();
                (x, IntegerTerm::Variable(y).into())
            } else {
                let y: SharedIntegerTerm = IntegerTerm::Variable(y).into();
                (IntegerTerm::Variable(x).into(), y)
            };
            let mut atoms = Atoms::default();
            let form = operand(&x, SyntaxTerm::Binding("x".into()), true, &mut atoms).add(
                &operand(&y, SyntaxTerm::Binding("y".into()), true, &mut atoms)
                    .scaled(&BigInt::from(-1)),
            );
            format!("{:?}", expression(&form, &atoms).surface)
        };
        let in_plan_order = render(true);
        assert_eq!(render(false), in_plan_order);
        assert!(
            in_plan_order.find("\"x\"") < in_plan_order.find("\"y\""),
            "{in_plan_order}"
        );
    }

    /// A verification's written proof does not depend on another
    /// verification that is live at the same time. The other session spells
    /// `b` before `a`, so while it holds its terms, `b`'s interned term is the
    /// older one.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: three verifications"]
    fn expansion_does_not_depend_on_another_live_verification() {
        const C: &str = "int add(int a, int b) { return a + b; }";
        const PROOF: &str = "verifying \"add.c\"; int add(int a, int b) { requires 0 <= a and a <= 100; requires 0 <= b and b <= 100; ensures result == a + b; }";
        const OTHER_C: &str = "int add(int a, int b) { return b + a; }";
        const OTHER: &str = "verifying \"add.c\"; int add(int a, int b) { requires 0 <= b and b <= 100; requires 0 <= a and a <= 100; ensures result == b + a; }";
        fn on_thread<R: Send + 'static>(run: impl FnOnce() -> R + Send + 'static) -> R {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn(run)
                .unwrap()
                .join()
                .unwrap()
        }
        fn expand() -> String {
            let sources = [("add.c", C)];
            let label = crate::surface::claim_labels::claim(PROOF, &sources, "ensures");
            expand_c_claim_source_by_label(PROOF, &sources, &label)
                .unwrap_or_else(|error| panic!("{}", error.report()))
        }
        let alone = on_thread(expand);
        let (held, holding) = std::sync::mpsc::channel();
        let (release, released) = std::sync::mpsc::channel::<()>();
        let holder = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let session =
                    crate::surface::ProgramVerificationSession::new(OTHER, &[("add.c", OTHER_C)])
                        .unwrap_or_else(|error| panic!("{}", error.report()));
                held.send(()).unwrap();
                released.recv().unwrap();
                drop(session);
            })
            .unwrap();
        holding.recv().unwrap();
        let beside_another = on_thread(expand);
        release.send(()).unwrap();
        holder.join().unwrap();
        assert_eq!(alone, beside_another);
    }
}

#[cfg(test)]
mod scaling_tests {
    use super::tests::*;
    include!("../../../scaling_tests/surface/proof/smart_closures/integer_composition/tests.rs");
}

/// Whether a `defined` candidate's root operation has an operand that owes a
/// domain of its own: an operation or a read rather than a name or literal.
/// Its claim is then that operation's domain alone, over operand values
/// whose own domains the theorem's arguments carry.
pub(super) fn domain_has_compound_operand(domain: &SyntaxProposition) -> bool {
    // A C fragment's operand owes a domain unless it is a value or a local:
    // a static or global object is a memory read.
    fn compound_fragment(operand: &ProgramExpression) -> bool {
        match operand {
            ProgramExpression::Value(_) => false,
            ProgramExpression::Variable(name) => !matches!(
                name,
                crate::kernel::BindingName::Named(_) | crate::kernel::BindingName::Local(_)
            ),
            ProgramExpression::Cast { expression, .. } => compound_fragment(expression),
            _ => true,
        }
    }
    fn compound(operand: &SyntaxTerm) -> bool {
        match operand {
            SyntaxTerm::Binding(_)
            | SyntaxTerm::ProgramBinding(_)
            | SyntaxTerm::IntegerLiteral(_) => false,
            SyntaxTerm::ProgramExpression(fragment) => compound_fragment(fragment),
            _ => true,
        }
    }
    let SyntaxProposition::Defined { expression } = domain else {
        return false;
    };
    let mut root = expression;
    loop {
        match root {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::MachineContext(_, inner)
            | SyntaxTerm::IntegerContext(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => root = inner,
            SyntaxTerm::CUnary { operand, .. } => root = operand,
            _ => break,
        }
    }
    match root {
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => compound(left) || compound(right),
        SyntaxTerm::ProgramExpression(
            ProgramExpression::Add(left, right)
            | ProgramExpression::Subtract(left, right)
            | ProgramExpression::Multiply(left, right),
        ) => compound_fragment(left) || compound_fragment(right),
        _ => false,
    }
}
