//! Local normalization at one arbitrary unsigned format. The modular rule
//! compares polynomials without ever dividing a coefficient. The exact rule
//! uses the canonical interval of each observation, optionally splitting one
//! sum or difference at the carry. Both see only the selected terms.
mod bits;
mod polynomial;

use crate::kernel::{
    IntegerComparisonOperator as Relation, KernelIntegerOperator as Arithmetic, KernelTerm,
    KernelTermNode as Node, KernelType, Proposition, Term, machine_integer::uintn::Operator as Op,
};
use num_traits::ToPrimitive;
use polynomial::{Atom, Polynomial as Poly, ShiftCount};

fn application(root: &KernelTerm) -> Option<(Op, &str, &[KernelTerm])> {
    let (name, operands) = match root.node() {
        Node::Call { name, arguments } => (name, arguments),
        Node::AlgebraicCall(call) => (&call.name, &call.arguments),
        _ => return None,
    };
    let (op, name) = Op::from_name(name)?;
    Some((op, name, operands))
}

fn word_at(root: &KernelTerm, name: &str) -> bool {
    matches!(root.ty(), KernelType::Algebraic(ty) if ty.is_parameter() && ty.name() == name)
}

/// A single literal at this exact parameter. A count at another
/// parameter cannot select a factor or a shift rule.
fn literal_value(word: &KernelTerm, parameter: &str) -> Option<u8> {
    let (Op::Literal, name, [n]) = application(word)? else {
        return None;
    };
    let Node::IntegerLiteral(value) = n.node() else {
        return None;
    };
    (name == parameter).then(|| value.to_u8()).flatten()
}

fn literal(word: &KernelTerm, parameter: &str, value: u8) -> bool {
    literal_value(word, parameter) == Some(value)
}

fn shift_count(k: &KernelTerm, parameter: &str) -> ShiftCount {
    literal_value(k, parameter).map_or(ShiftCount::Term(k.id()), ShiftCount::Literal)
}

// A shift's own evaluation obligation guarantees k < W. Keep a power
// symbolic if it cannot be represented by a positive i128 coefficient.
fn scale(k: &KernelTerm, parameter: &str) -> Poly {
    match literal_value(k, parameter) {
        Some(count @ 0..=126) => Poly::constant(1_i128 << count),
        _ => Poly::atom(Atom::Power(k.id())),
    }
}

// The same quotient arises from x >> k, x / (1 << k), and x / d
// when d is a literal equal to 2^k. Preserve the exact count otherwise.
fn power_of_two(divisor: &KernelTerm, parameter: &str) -> Option<ShiftCount> {
    if let Some(n) = literal_value(divisor, parameter) {
        return n
            .is_power_of_two()
            .then(|| ShiftCount::Literal(n.trailing_zeros() as u8));
    }
    let (Op::ShiftLeft, name, [one, k]) = application(divisor)? else {
        return None;
    };
    (name == parameter && literal(one, name, 1)).then(|| shift_count(k, name))
}

fn quotient(x: &KernelTerm, divisor: &KernelTerm, parameter: &str) -> Atom {
    if let Some(count) = power_of_two(divisor, parameter) {
        return Atom::RightShift(x.id(), count);
    }
    Atom::Quotient(x.id(), divisor.id())
}

struct Reading<'a> {
    parameter: &'a str,
    remaining: usize,
    /// None retains the observation. Some gives a value justified by
    /// this branch, keyed by the *whole* observed word.
    expanded: Option<(u64, &'a Poly)>,
    candidate: Option<KernelTerm>,
}

impl<'a> Reading<'a> {
    fn new(parameter: &'a str) -> Self {
        Self {
            parameter,
            remaining: 64,
            expanded: None,
            candidate: None,
        }
    }

    fn charge(&mut self) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        crate::instrumentation::record_deterministic_work(1);
        Some(())
    }

    fn word(&mut self, root: &KernelTerm, modular: bool) -> Option<Poly> {
        self.charge()?;
        if !word_at(root, self.parameter) {
            return None;
        }
        if !modular
            && let Some((id, value)) = self.expanded
            && id == root.id()
        {
            return Some(value.clone());
        }
        if let Some((op, name, args)) = application(root) {
            if name != self.parameter {
                return None;
            }
            match (op, args) {
                (Op::Literal, [value]) => {
                    let Node::IntegerLiteral(n) = value.node() else {
                        return None;
                    };
                    return Some(Poly::constant(i128::from(n.to_u8()?)));
                }
                (Op::ShiftLeft | Op::ShiftRight, [x, k]) if literal(k, name, 0) => {
                    return self.word(x, modular);
                }
                (Op::ShiftRight, [x, k]) => {
                    if !modular && self.candidate.is_none() {
                        self.candidate = Some(root.clone());
                    }
                    return Some(Poly::atom(Atom::RightShift(x.id(), shift_count(k, name))));
                }
                (Op::ShiftLeft, [x, k]) if modular || literal(x, name, 1) => {
                    return self.word(x, modular)?.times(&scale(k, name));
                }
                (Op::Complement, [x]) if modular => {
                    return Poly::constant(-1).minus(&self.word(x, true)?);
                }
                (Op::Divide, [x, y]) if power_of_two(y, name) == Some(ShiftCount::Literal(0)) => {
                    return self.word(x, modular);
                }
                (Op::Remainder, [_, y])
                    if power_of_two(y, name) == Some(ShiftCount::Literal(0)) =>
                {
                    return Some(Poly::default());
                }
                (Op::Divide | Op::Remainder, [x, y]) => {
                    if !modular && self.candidate.is_none() {
                        self.candidate = Some(root.clone());
                    }
                    return Some(Poly::atom(if op == Op::Divide {
                        quotient(x, y, name)
                    } else {
                        Atom::Remainder(x.id(), y.id())
                    }));
                }
                (Op::Wrap | Op::Exact, [value]) if modular => return self.integer(value, true),
                (Op::Add | Op::Subtract | Op::Multiply, [a, b]) if modular => {
                    let a = self.word(a, true)?;
                    let b = self.word(b, true)?;
                    return match op {
                        Op::Add => a.plus(&b),
                        Op::Subtract => a.minus(&b),
                        _ => a.times(&b),
                    };
                }
                _ if !modular && self.candidate.is_none() => self.candidate = Some(root.clone()),
                _ => {}
            }
        }
        Some(Poly::atom(Atom::Word(root.id())))
    }

    fn integer(&mut self, root: &KernelTerm, modular: bool) -> Option<Poly> {
        self.charge()?;
        if root.ty() != &KernelType::Integer {
            return None;
        }
        if let Some((op, name, args)) = application(root)
            && name == self.parameter
        {
            return match (op, args) {
                (Op::Observe, [arg]) => self.word(arg, modular),
                (Op::Bits, []) => Some(Poly::atom(Atom::Bits)),
                (Op::Max, []) if modular => Some(Poly::constant(-1)),
                (Op::Max, []) => Poly::atom(Atom::Modulus).minus(&Poly::constant(1)),
                (Op::Modulus, []) if modular => Some(Poly::default()),
                (Op::Modulus, []) => Some(Poly::atom(Atom::Modulus)),
                _ => None,
            };
        }
        match root.node() {
            Node::IntegerLiteral(n) => Some(Poly::constant(n.to_i128()?)),
            Node::IntegerOperation {
                operator,
                arguments,
            } => match (operator, arguments.as_slice()) {
                (Arithmetic::Negate, [x]) => Poly::default().minus(&self.integer(x, modular)?),
                (op @ (Arithmetic::Add | Arithmetic::Subtract | Arithmetic::Multiply), [x, y]) => {
                    let a = self.integer(x, modular)?;
                    let b = self.integer(y, modular)?;
                    match op {
                        Arithmetic::Add => a.plus(&b),
                        Arithmetic::Subtract => a.minus(&b),
                        _ => a.times(&b),
                    }
                }
                _ => Some(Poly::atom(Atom::Other(root.id()))),
            },
            _ => Some(Poly::atom(Atom::Other(root.id()))),
        }
    }
}

pub(super) fn modular_equality(left: &KernelTerm, right: &KernelTerm) -> bool {
    let Some((_, parameter, _)) = application(left).or_else(|| application(right)) else {
        return false;
    };
    let mut reading = Reading::new(parameter);
    matches!((reading.word(left, true), reading.word(right, true)), (Some(a), Some(b)) if a == b)
        || bits::equal_at_every_position(left, right, &[], parameter) == Some(true)
}

/// Normalize to a comparison with zero. Strict inequalities use discreteness.
#[derive(Clone, Copy)]
enum Test {
    Nonnegative,
    Equal,
    Different,
}

#[derive(Clone)]
struct Claim {
    test: Test,
    value: Poly,
}

struct Comparison {
    left: KernelTerm,
    right: KernelTerm,
    op: Relation,
    truth: bool,
}

impl Comparison {
    fn read(goal: &Proposition) -> Option<Self> {
        if let Some((op, [left, right], truth)) = goal.written_integer_comparison() {
            return Some(Self {
                left: left.root().clone(),
                right: right.root().clone(),
                op,
                truth,
            });
        }
        let ([left, right], truth) = match goal {
            Proposition::ConditionIs(condition, truth) => {
                (condition.operand_view().algebraic_equality()?, *truth)
            }
            Proposition::Equal(Term::Algebraic(a), Term::Algebraic(b)) => {
                ([a.kernel_operand(), b.kernel_operand()], true)
            }
            Proposition::Not(body) if !matches!(body.as_ref(), Proposition::Not(_)) => {
                let mut result = Self::read(body)?;
                result.truth = !result.truth;
                return Some(result);
            }
            _ => return None,
        };
        Some(Self {
            left,
            right,
            op: Relation::Equal,
            truth,
        })
    }

    fn parameter(&self) -> Option<&str> {
        for root in [&self.left, &self.right] {
            if let Some((_, name, _)) = application(root) {
                return Some(name);
            }
            if let Node::IntegerOperation { arguments, .. } = root.node()
                && let Some((_, name, _)) = arguments.iter().find_map(application)
            {
                return Some(name);
            }
        }
        None
    }

    fn claim(&self, reading: &mut Reading<'_>) -> Option<Claim> {
        let mut value = |term: &KernelTerm| {
            if term.ty() == &KernelType::Integer {
                reading.integer(term, false)
            } else {
                reading.word(term, false)
            }
        };
        let (a, b) = (value(&self.left)?, value(&self.right)?);
        use Relation::*;
        use Test as T;
        let (test, value) = match (self.op, self.truth) {
            (Equal, true) | (NotEqual, false) => (T::Equal, a.minus(&b)?),
            (Equal, false) | (NotEqual, true) => (T::Different, a.minus(&b)?),
            (LessThan, true) | (GreaterEqual, false) => {
                (T::Nonnegative, b.minus(&a)?.minus(&Poly::constant(1))?)
            }
            (LessEqual, true) | (GreaterThan, false) => (T::Nonnegative, b.minus(&a)?),
            (GreaterThan, true) | (LessEqual, false) => {
                (T::Nonnegative, a.minus(&b)?.minus(&Poly::constant(1))?)
            }
            (GreaterEqual, true) | (LessThan, false) => (T::Nonnegative, a.minus(&b)?),
        };
        Some(Claim { test, value })
    }
}

/// A selected difference or its reverse, plus a nonnegative expression.
fn follows(value: &Poly, premises: &[Claim]) -> bool {
    value.nonnegative()
        || premises.iter().any(|claim| {
            let d = &claim.value;
            let positive = || value.clone().minus(d).is_some_and(|p| p.nonnegative());
            let negative = || value.clone().plus(d).is_some_and(|p| p.nonnegative());
            match claim.test {
                Test::Nonnegative => positive(),
                Test::Equal => positive() || negative(),
                Test::Different => {
                    // If d >= 0 and d != 0, then d-1 >= 0. Likewise for -d.
                    let Some(next) = value.clone().plus(&Poly::constant(1)) else {
                        return false;
                    };
                    (d.nonnegative() && next.clone().minus(d).is_some_and(|p| p.nonnegative()))
                        || (Poly::default().minus(d).is_some_and(|p| p.nonnegative())
                            && next.plus(d).is_some_and(|p| p.nonnegative()))
                }
            }
        })
}

fn entails(goal: Claim, premises: &[Claim]) -> Option<bool> {
    let d = goal.value;
    match goal.test {
        Test::Nonnegative => Some(follows(&d, premises)),
        Test::Equal => Some(
            d.is_zero()
                || (follows(&d, premises) && follows(&Poly::default().minus(&d)?, premises)),
        ),
        Test::Different => Some(
            follows(&d.clone().minus(&Poly::constant(1))?, premises)
                || follows(&Poly::constant(-1).minus(&d)?, premises)
                || premises.iter().any(|c| {
                    matches!(c.test, Test::Different)
                        && (d == c.value || d.clone().plus(&c.value).is_some_and(|p| p.is_zero()))
                }),
        ),
    }
}

/// For words at the same format, two differences with the same
/// polynomial (or its negative) vanish together modulo M. Check the
/// direction and the comparison kind before using that equivalence.
/// In particular, equal *multiples* cannot establish equal words.
fn transported_equality(goal: &Comparison, inputs: &[Comparison], parameter: &str) -> Option<bool> {
    let mut read = Reading::new(parameter);
    let mut difference = |claim: &Comparison| -> Option<Poly> {
        if claim.op != Relation::Equal || claim.truth != goal.truth {
            return None;
        }
        read.word(&claim.left, true)?
            .minus(&read.word(&claim.right, true)?)
    };
    let goal_difference = difference(goal)?;
    for input in inputs {
        if let Some(cited) = difference(input)
            && (cited == goal_difference || cited.plus(&goal_difference)?.is_zero())
        {
            return Some(true);
        }
    }
    None
}

/// On a positive divisor the truncating Integer operations have the
/// quotient and remainder of unsigned division. Match the two ordered
/// operands and the operator. Zero remains opaque in a specification.
fn observes_division(
    goal: &Comparison,
    parameter: &str,
    word: &KernelTerm,
    op: Op,
    operands: [&KernelTerm; 2],
) -> bool {
    if !matches!(
        (goal.op, goal.truth),
        (Relation::Equal, true) | (Relation::NotEqual, false)
    ) {
        return false;
    }
    let observes = |term: &KernelTerm, input: &KernelTerm| {
        matches!(application(term), Some((Op::Observe, name, [actual]))
            if name == parameter && actual == input)
    };
    let other = if observes(&goal.left, word) {
        &goal.right
    } else if observes(&goal.right, word) {
        &goal.left
    } else {
        return false;
    };
    let Node::IntegerOperation {
        operator,
        arguments,
    } = other.node()
    else {
        return false;
    };
    matches!(
        (op, *operator),
        (Op::Divide, Arithmetic::TruncatingQuotient)
            | (Op::Remainder, Arithmetic::TruncatingRemainder)
    ) && matches!(arguments.as_slice(),[a,b] if observes(a,operands[0]) && observes(b,operands[1]))
}

fn exact(goal: &Comparison, inputs: &[Comparison], parameter: &str) -> Option<bool> {
    let mut read = Reading::new(parameter);
    let target = goal.claim(&mut read)?;
    let premises = inputs
        .iter()
        .map(|p| p.claim(&mut read))
        .collect::<Option<Vec<_>>>()?;
    if entails(target.clone(), &premises)? {
        return Some(true);
    }
    let word = read.candidate.take()?;
    let (op, _, args) = application(&word)?;
    let modulus = Poly::atom(Atom::Modulus);
    let one = Poly::constant(1);
    let branch = |value: &Poly, guard: Option<Poly>| -> Option<bool> {
        let mut reading = Reading::new(parameter);
        reading.expanded = Some((word.id(), value));
        let target = goal.claim(&mut reading)?;
        let mut premises = inputs
            .iter()
            .map(|p| p.claim(&mut reading))
            .collect::<Option<Vec<_>>>()?;
        if let Some(guard) = guard {
            // An excluded carry case cannot contribute a counterexample.
            if follows(&Poly::constant(-1).minus(&guard)?, &premises) {
                return Some(true);
            }
            premises.push(Claim {
                test: Test::Nonnegative,
                value: guard,
            });
        }
        if follows(&Poly::constant(-1), &premises) {
            return Some(true);
        }
        entails(target, &premises)
    };
    match (op, args) {
        (Op::Add, [a, b]) => {
            // X+Y is in [0,2M-2]. Split at M.
            let sum = read.word(a, false)?.plus(&read.word(b, false)?)?;
            let carry = sum.clone().minus(&modulus)?;
            Some(
                branch(&sum, Some(Poly::constant(-1).minus(&carry)?))?
                    && branch(&carry, Some(carry.clone()))?,
            )
        }
        (Op::Subtract, [a, b]) => {
            let diff = read.word(a, false)?.minus(&read.word(b, false)?)?;
            Some(
                branch(&diff, Some(diff.clone()))?
                    && branch(
                        &diff.clone().plus(&modulus)?,
                        Some(Poly::constant(-1).minus(&diff)?),
                    )?,
            )
        }
        (Op::Multiply, [a, b]) => {
            let product = read.word(a, false)?.times(&read.word(b, false)?)?;
            if !follows(&modulus.minus(&one)?.minus(&product)?, &premises) {
                return None;
            }
            branch(&product, None)
        }
        (Op::Complement, [x]) => {
            let inverted = modulus.minus(&one)?.minus(&read.word(x, false)?)?;
            branch(&inverted, None)
        }
        (Op::ShiftLeft, [x, k]) => {
            let product = read.word(x, false)?.times(&scale(k, parameter))?;
            if !follows(&modulus.minus(&one)?.minus(&product)?, &premises) {
                return None;
            }
            branch(&product, None)
        }
        (Op::ShiftRight, [x, k]) => {
            // floor(X/2^k) <= X for a nonnegative X and a valid count.
            let upper = read.word(x, false)?.minus(&Poly::atom(Atom::RightShift(
                x.id(),
                shift_count(k, parameter),
            )))?;
            let mut bounds = premises;
            bounds.push(Claim {
                test: Test::Nonnegative,
                value: upper,
            });
            entails(target, &bounds)
        }
        (Op::Divide | Op::Remainder, [x, y]) => {
            let dividend = read.word(x, false)?;
            let divisor = read.word(y, false)?;
            let positive = divisor.clone().minus(&one)?;
            if !follows(&positive, &premises) {
                return None;
            }
            if observes_division(goal, parameter, &word, op, [x, y]) {
                return Some(true);
            }
            // X=QY+R, 0<=R<Y. Both Q and R are bounded above by X.
            // Cite only this ordered pair. The same atoms occur whether
            // the written observation starts with the quotient or remainder.
            let q = Poly::atom(quotient(x, y, parameter));
            let r = Poly::atom(Atom::Remainder(x.id(), y.id()));
            let mut bounds = premises;
            bounds.push(Claim {
                test: Test::Equal,
                value: dividend.clone().minus(&q.times(&divisor)?)?.minus(&r)?,
            });
            for value in [
                positive.minus(&r)?,
                dividend.clone().minus(&q)?,
                dividend.minus(&r)?,
            ] {
                bounds.push(Claim {
                    test: Test::Nonnegative,
                    value,
                });
            }
            entails(target, &bounds)
        }
        (Op::Wrap | Op::Exact, [n]) => {
            let value = read.integer(n, false)?;
            for representative in [
                value.clone(),
                value.clone().plus(&modulus)?,
                value.minus(&modulus)?,
            ] {
                if follows(&representative, &premises)
                    && follows(
                        &modulus.clone().minus(&one)?.minus(&representative)?,
                        &premises,
                    )
                {
                    return branch(&representative, None);
                }
            }
            None
        }
        _ => None,
    }
}

/// A conversion can state the same endpoint as `0 <= n` or
/// `n <= max<T>()`. Query only that operand at that very parameter.
pub(in crate::kernel) fn stated_endpoint(
    goal: &Proposition,
    facts: &crate::kernel::PureFactContext,
) -> bool {
    let Some((op, [value, bound], true)) = goal.written_integer_comparison() else {
        return false;
    };
    let stated = |claim| {
        super::order_claim_forms(claim)
            .iter()
            .any(|form| facts.contains_assumed_exact(form))
    };
    match op {
        Relation::GreaterEqual if matches!(bound.root().node(), Node::IntegerLiteral(n) if num_traits::Zero::is_zero(n)) => {
            stated(goal)
        }
        Relation::LessThan => {
            let Some((Op::Modulus, name, [])) = application(bound.root()) else {
                return false;
            };
            let signature = Op::Max.signature(name).expect("maximum signature");
            let maximum = crate::kernel::SharedIntegerTerm::from_root(
                KernelTerm::call(&signature, Vec::new()).expect("nullary maximum"),
            );
            let upper = Relation::LessEqual.written(value, maximum);
            stated(&Proposition::condition_is(upper, true))
        }
        _ => false,
    }
}

/// A shallow dispatch test. Search can select this rule without
/// constructing or checking the result speculatively.
pub fn has_unsigned_operation(goal: &Proposition) -> bool {
    Comparison::read(goal).is_some_and(|c| c.parameter().is_some())
}

pub(in crate::kernel) fn checks(goal: &Proposition, premises: &[Proposition]) -> bool {
    checks_polarity(goal, premises, true)
}

pub(super) fn checks_polarity(
    goal: &Proposition,
    premises: &[Proposition],
    expected: bool,
) -> bool {
    if premises.len() > 4 {
        return false;
    }
    let Some(mut goal) = Comparison::read(goal) else {
        return false;
    };
    goal.truth = goal.truth == expected;
    let Some(inputs) = premises
        .iter()
        .map(Comparison::read)
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let Some(parameter) = goal
        .parameter()
        .or_else(|| inputs.iter().find_map(Comparison::parameter))
    else {
        return false;
    };
    (goal.op == Relation::Equal
        && goal.truth
        && bits::equal_at_every_position(&goal.left, &goal.right, &inputs, parameter) == Some(true))
        || (!inputs.is_empty() && transported_equality(&goal, &inputs, parameter) == Some(true))
        || exact(&goal, &inputs, parameter) == Some(true)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/fact_reasoning/uintn.rs");
}

#[cfg(test)]
mod tests;
