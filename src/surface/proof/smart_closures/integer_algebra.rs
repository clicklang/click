//! Bounded algebra discovery whose output contains only named laws and local checks.
//! Products are expanded here, never by a simple checker. Calls and reads are atoms.
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::{IntegerNode, KernelIntegerOperator as IntOp, SharedIntegerTerm};
use integer_composition::{add, multiply as mul, negate as neg, subtract};
type Expr = Operand;
/// A polynomial over the normalization's atoms, each monomial keyed by its
/// atoms' first-appearance indices. Interner ids never order output: an id
/// depends on which terms other live verifications interned first.
type Poly = BTreeMap<Vec<usize>, BigInt>;
/// The pre-check's shape, keyed by interned term ids; it is only compared.
type Shape = BTreeMap<Vec<u64>, BigInt>;

fn num(n: impl Into<BigInt>) -> Expr {
    let n = n.into();
    Expr {
        surface: super::super::surface_synthesis::integer_typed_expression(
            surface_signed_integer_literal(&n),
        ),
        term: crate::kernel::IntegerTerm::constant(n).into(),
    }
}

struct Identity(Expr, Expr);

impl Identity {
    fn reversed(self) -> Self {
        Self(self.1, self.0)
    }

    fn citation(self) -> Option<CitedPremise> {
        let Self(a, b) = self;
        if a.term == b.term {
            return None;
        }
        Some(CitedPremise {
            kernel: CitedPremise::integer_relation(Op::Equal, a.term, b.term),
            spelling: SyntaxProposition::Comparison {
                left: super::super::surface_synthesis::integer_typed_expression(a.surface),
                operator: ComparisonOperator::Equal,
                right: b.surface,
            },
        })
    }
}

enum Reason {
    Rewrites(Vec<Identity>),
    Law(&'static str, Vec<Expr>),
}

/// Distribution only visits the sums constructed from normalized monomials.
fn addends(e: &Expr) -> Option<[Expr; 2]> {
    let (IntegerNode::Binary(IntOp::Add, a, b), SyntaxTerm::Add(x, y)) =
        (e.term.node(), &e.surface)
    else {
        return None;
    };
    Some([
        Expr {
            term: a,
            surface: x.as_ref().clone(),
        },
        Expr {
            term: b,
            surface: y.as_ref().clone(),
        },
    ])
}

fn sum(terms: impl IntoIterator<Item = Expr>) -> Expr {
    terms.into_iter().reduce(add).unwrap_or_else(|| num(0))
}
fn product(terms: &[Expr]) -> Expr {
    match terms {
        [] => num(1),
        [one] => one.clone(),
        [head, tail @ ..] => mul(head.clone(), product(tail)),
    }
}
// Reject non-identities before evaluating Surface arguments or selecting laws.
// In particular, native arithmetic stays an atom while its bridge is proved.
fn symbolic_shape(
    term: &SharedIntegerTerm,
    depth: usize,
    memo: &mut std::collections::HashMap<u64, Shape>,
) -> Option<Shape> {
    if depth >= 256 || crate::instrumentation::deadline_exceeded_with_work(1) {
        return None;
    }
    if let Some(shape) = memo.get(&term.id()) {
        if crate::instrumentation::deadline_exceeded_with_work(shape.len()) {
            return None;
        }
        return Some(shape.clone());
    }
    let mut shape = if let Some(value) = term.as_constant() {
        BTreeMap::from([(vec![], value.clone())])
    } else {
        match term.node() {
            IntegerNode::Binary(operator @ (IntOp::Add | IntOp::Subtract), a, b) => {
                let mut left = symbolic_shape(&a, depth + 1, memo)?;
                for (keys, value) in symbolic_shape(&b, depth + 1, memo)? {
                    if crate::instrumentation::deadline_exceeded_with_work(
                        value.bits() as usize + 1,
                    ) {
                        return None;
                    }
                    *left.entry(keys).or_default() += if operator == IntOp::Subtract {
                        -value
                    } else {
                        value
                    };
                }
                left
            }
            IntegerNode::Negate(value) => symbolic_shape(&value, depth + 1, memo)?
                .into_iter()
                .map(|(keys, value)| (keys, -value))
                .collect(),
            IntegerNode::Binary(IntOp::Multiply, a, b) => {
                let left = symbolic_shape(&a, depth + 1, memo)?;
                let right = symbolic_shape(&b, depth + 1, memo)?;
                let mut result = Shape::new();
                for (x, a) in left {
                    for (y, b) in &right {
                        if crate::instrumentation::deadline_exceeded_with_work(
                            (a.bits() as usize + 1).saturating_mul(b.bits() as usize + 1),
                        ) {
                            return None;
                        }
                        let mut keys = x.clone();
                        keys.extend(y);
                        keys.sort_unstable();
                        *result.entry(keys).or_default() += &a * b;
                        if result.len() > 4096 {
                            return None;
                        }
                    }
                }
                result
            }
            _ => BTreeMap::from([(vec![term.value_reading_or_self().id()], BigInt::one())]),
        }
    };
    shape.retain(|_, value| !value.is_zero());
    if shape.len() > 4096 {
        return None;
    }
    memo.insert(term.id(), shape.clone());
    Some(shape)
}

#[derive(Clone)]
struct Term {
    keys: Vec<usize>,
    coefficient: BigInt,
}
struct Normal {
    poly: Poly,
    expression: Expr,
}
struct Algebra<'p, 'a> {
    proof: &'p Proof<'a>,
    /// Atoms in first-appearance order, and each interned term's index.
    atoms: Vec<(SharedIntegerTerm, Expr)>,
    atom_indices: std::collections::HashMap<u64, usize>,
    steps: Vec<(CitedPremise, Reason)>,
    memo: std::collections::HashMap<u64, (Expr, Poly)>,
    depth: usize,
}
impl<'p, 'a> Algebra<'p, 'a> {
    fn charge(&self, n: usize) -> Result<(), ClickError> {
        if self.steps.len() >= 4096 || crate::instrumentation::deadline_exceeded_with_work(n) {
            Err(self
                .proof
                .step_error("Integer algebra expansion reached its work or 4096-step bound"))
        } else {
            Ok(())
        }
    }
    fn record(&mut self, a: Expr, b: Expr, reason: Reason) -> Result<Identity, ClickError> {
        self.charge(1)?;
        if let Some(claim) = Identity(a.clone(), b.clone()).citation() {
            self.steps.push((claim, reason));
        }
        Ok(Identity(a, b))
    }

    fn known(&mut self, a: Expr, b: Expr) -> Result<Identity, ClickError> {
        self.record(a, b, Reason::Rewrites(Vec::new()))
    }

    fn law(
        &mut self,
        name: &'static str,
        args: Vec<Expr>,
        a: Expr,
        b: Expr,
    ) -> Result<Identity, ClickError> {
        self.record(a, b, Reason::Law(name, args))
    }

    fn term(&self, t: &Term) -> Expr {
        if t.keys.is_empty() {
            return num(t.coefficient.clone());
        }
        let m = product(
            &t.keys
                .iter()
                .map(|k| self.atoms[*k].1.clone())
                .collect::<Vec<_>>(),
        );
        if t.coefficient.is_one() {
            m
        } else if t.coefficient == BigInt::from(-1) {
            neg(m)
        } else {
            mul(num(t.coefficient.clone()), m)
        }
    }
    fn terms(p: &Poly) -> Vec<Term> {
        p.iter()
            .map(|(keys, c)| Term {
                keys: keys.clone(),
                coefficient: c.clone(),
            })
            .collect()
    }
    fn expression(&self, p: &Poly) -> Expr {
        sum(Self::terms(p).iter().map(|t| self.term(t)))
    }
    fn factor_items(&self, t: &Term) -> Vec<(Option<usize>, Expr)> {
        // Keep actual coefficients, never introduce synthetic unit factors.
        let coefficient = (!t.coefficient.is_one() || t.keys.is_empty())
            .then(|| (None, num(t.coefficient.clone())));
        coefficient
            .into_iter()
            .chain(t.keys.iter().map(|k| (Some(*k), self.atoms[*k].1.clone())))
            .collect()
    }
    fn factors(&self, t: &Term) -> Vec<Expr> {
        self.factor_items(t)
            .into_iter()
            .map(|(_, expression)| expression)
            .collect()
    }
    // Flatten a product of two right-associated chains using one named law per link.
    fn concatenate(&mut self, a: &[Expr], b: &[Expr]) -> Result<Expr, ClickError> {
        self.charge(a.len() + b.len())?;
        let raw = mul(product(a), product(b));
        if a.len() <= 1 {
            return Ok(raw);
        }
        let tail = product(&a[1..]);
        let rhs = mul(a[0].clone(), mul(tail.clone(), product(b)));
        self.law(
            "multiply_associative",
            vec![a[0].clone(), tail, product(b)],
            raw.clone(),
            rhs,
        )?;
        self.concatenate(&a[1..], b)?;
        let target = product(&a.iter().chain(b).cloned().collect::<Vec<_>>());
        self.known(raw, target.clone())?;
        Ok(target)
    }
    fn multiply_terms(&mut self, a: &Term, b: &Term) -> Result<Term, ClickError> {
        self.charge(
            (a.coefficient.bits() as usize + 1).saturating_mul(b.coefficient.bits() as usize + 1),
        )?;
        let raw = mul(self.term(a), self.term(b));
        // Expose signed coefficients without introducing unit factors.
        for t in [a, b] {
            if t.coefficient == BigInt::from(-1) && !t.keys.is_empty() {
                let m = product(
                    &t.keys
                        .iter()
                        .map(|k| self.atoms[*k].1.clone())
                        .collect::<Vec<_>>(),
                );
                self.law(
                    "negate_as_product",
                    vec![m.clone()],
                    neg(m.clone()),
                    mul(num(-1), m),
                )?;
            }
            self.known(self.term(t), product(&self.factors(t)))?;
        }
        let fa = self.factors(a);
        let fb = self.factors(b);
        let explicit = mul(product(&fa), product(&fb));
        self.known(raw.clone(), explicit.clone())?;
        let flattened = self.concatenate(&fa, &fb)?;
        let mut fs = self.factor_items(a);
        fs.extend(self.factor_items(b));
        let mut rewrites = Vec::new();
        for end in (1..fs.len()).rev() {
            for i in 0..end {
                self.charge(1)?;
                if fs[i].0 <= fs[i + 1].0 {
                    continue;
                }
                let (x, y) = (fs[i].1.clone(), fs[i + 1].1.clone());
                let p = if i + 2 == fs.len() {
                    self.law(
                        "multiply_commutative",
                        vec![x.clone(), y.clone()],
                        mul(x.clone(), y.clone()),
                        mul(y, x),
                    )?
                } else {
                    let tail = product(
                        &fs[i + 2..]
                            .iter()
                            .map(|(_, e)| e.clone())
                            .collect::<Vec<_>>(),
                    );
                    self.law(
                        "multiply_swap_front",
                        vec![x.clone(), y.clone(), tail.clone()],
                        mul(x.clone(), mul(y.clone(), tail.clone())),
                        mul(y, mul(x, tail)),
                    )?
                };
                rewrites.push(p);
                fs.swap(i, i + 1);
            }
        }
        let sorted = product(&fs.iter().map(|(_, e)| e.clone()).collect::<Vec<_>>());
        self.record(flattened, sorted.clone(), Reason::Rewrites(rewrites))?;
        let coefficient = &a.coefficient * &b.coefficient;
        let mut keys = a.keys.clone();
        keys.extend(&b.keys);
        keys.sort_unstable();
        let t = Term { keys, coefficient };
        let mut finish = Vec::new();
        if fs.iter().take_while(|(key, _)| key.is_none()).count() == 2 {
            let numeric = self.known(
                mul(num(a.coefficient.clone()), num(b.coefficient.clone())),
                num(t.coefficient.clone()),
            )?;
            if fs.len() > 2 {
                let tail = product(&fs[2..].iter().map(|(_, e)| e.clone()).collect::<Vec<_>>());
                let association = self.law(
                    "multiply_associative",
                    vec![
                        num(a.coefficient.clone()),
                        num(b.coefficient.clone()),
                        tail.clone(),
                    ],
                    mul(
                        mul(num(a.coefficient.clone()), num(b.coefficient.clone())),
                        tail.clone(),
                    ),
                    sorted.clone(),
                )?;
                finish.push(association.reversed());
            }
            finish.push(numeric);
        }
        if t.coefficient == BigInt::from(-1) && !t.keys.is_empty() {
            let m = product(
                &t.keys
                    .iter()
                    .map(|k| self.atoms[*k].1.clone())
                    .collect::<Vec<_>>(),
            );
            self.law(
                "negate_as_product",
                vec![m.clone()],
                neg(m.clone()),
                mul(num(-1), m),
            )?;
        }
        self.record(sorted, self.term(&t), Reason::Rewrites(finish))?;
        self.known(raw, self.term(&t))?;
        Ok(t)
    }
    fn collect(&mut self, input: Expr, terms: Vec<Term>) -> Result<Normal, ClickError> {
        self.charge(terms.len())?;
        let raw = sum(terms.iter().map(|t| self.term(t)));
        self.known(input.clone(), raw.clone())?;
        let mut groups: BTreeMap<Vec<usize>, Vec<Term>> = BTreeMap::new();
        for t in terms {
            groups.entry(t.keys.clone()).or_default().push(t);
        }
        let grouped = sum(groups
            .values()
            .map(|ts| sum(ts.iter().map(|t| self.term(t)))));
        let order = self.known(raw.clone(), grouped.clone())?;
        let mut substitutions = vec![order];
        let mut poly = Poly::new();
        for (keys, ts) in groups {
            let group = sum(ts.iter().map(|t| self.term(t)));
            let mut acc = ts[0].clone();
            for next in &ts[1..] {
                let result = Term {
                    keys: keys.clone(),
                    coefficient: &acc.coefficient + &next.coefficient,
                };
                if keys.is_empty() {
                    self.known(add(self.term(&acc), self.term(next)), self.term(&result))?;
                } else {
                    let m = product(
                        &keys
                            .iter()
                            .map(|k| self.atoms[*k].1.clone())
                            .collect::<Vec<_>>(),
                    );
                    for t in [&acc, next, &result] {
                        if t.coefficient == BigInt::from(-1) {
                            self.law(
                                "negate_as_product",
                                vec![m.clone()],
                                neg(m.clone()),
                                mul(num(-1), m.clone()),
                            )?;
                        }
                        self.known(self.term(t), mul(num(t.coefficient.clone()), m.clone()))?;
                    }
                    self.law(
                        "multiply_add",
                        vec![
                            num(acc.coefficient.clone()),
                            num(next.coefficient.clone()),
                            m.clone(),
                        ],
                        mul(
                            add(num(acc.coefficient.clone()), num(next.coefficient.clone())),
                            m.clone(),
                        ),
                        add(
                            mul(num(acc.coefficient.clone()), m.clone()),
                            mul(num(next.coefficient.clone()), m),
                        ),
                    )?;
                    self.known(
                        add(num(acc.coefficient.clone()), num(next.coefficient.clone())),
                        num(result.coefficient.clone()),
                    )?;
                    self.known(add(self.term(&acc), self.term(next)), self.term(&result))?;
                }
                acc = result;
            }
            let p = self.known(group.clone(), self.term(&acc))?;
            if group != self.term(&acc) {
                substitutions.push(p);
            }
            if !acc.coefficient.is_zero() {
                poly.insert(keys, acc.coefficient);
            }
        }
        let expression = self.expression(&poly);
        self.record(raw, expression.clone(), Reason::Rewrites(substitutions))?;
        self.known(input, expression.clone())?;
        Ok(Normal { poly, expression })
    }
    fn distribute(&mut self, a: Expr, b: Expr) -> Result<Expr, ClickError> {
        self.charge(1)?;
        let raw = mul(a.clone(), b.clone());
        let expanded = if let Some([x, y]) = addends(&a) {
            self.law(
                "multiply_add",
                vec![x.clone(), y.clone(), b.clone()],
                raw.clone(),
                add(mul(x.clone(), b.clone()), mul(y.clone(), b.clone())),
            )?;
            add(
                self.distribute(x.clone(), b.clone())?,
                self.distribute(y.clone(), b)?,
            )
        } else if let Some([x, y]) = addends(&b) {
            self.law(
                "multiply_add_left",
                vec![a.clone(), x.clone(), y.clone()],
                raw.clone(),
                add(mul(a.clone(), x.clone()), mul(a.clone(), y.clone())),
            )?;
            add(
                self.distribute(a.clone(), x.clone())?,
                self.distribute(a, y.clone())?,
            )
        } else {
            return Ok(raw);
        };
        self.known(raw, expanded.clone())?;
        Ok(expanded)
    }
    fn multiply_by_minus_one(&mut self, n: Normal, on_left: bool) -> Result<Normal, ClickError> {
        let value = n.expression.clone();
        let right = mul(value.clone(), num(-1));
        let raw = if on_left {
            mul(num(-1), value.clone())
        } else {
            right.clone()
        };
        if on_left {
            self.law(
                "multiply_commutative",
                vec![num(-1), value.clone()],
                raw.clone(),
                right.clone(),
            )?;
        }
        let unit = mul(value.clone(), num(1));
        self.law(
            "multiply_negate",
            vec![value.clone(), num(1)],
            right,
            neg(unit.clone()),
        )?;
        self.known(unit, value)?;
        let result = self.negative(n)?;
        self.known(raw, result.expression.clone())?;
        Ok(result)
    }
    fn negative(&mut self, n: Normal) -> Result<Normal, ClickError> {
        let input = neg(n.expression.clone());
        let ts = Self::terms(&n.poly);
        // Sums of signed opaque atoms already belong to the additive checker.
        if ts
            .iter()
            .all(|term| term.keys.is_empty() || term.coefficient.abs().is_one())
        {
            let poly = n.poly.into_iter().map(|(keys, c)| (keys, -c)).collect();
            let expression = self.expression(&poly);
            self.known(input, expression.clone())?;
            return Ok(Normal { poly, expression });
        }
        let raw = sum(ts.iter().map(|t| neg(self.term(t))));
        self.known(input.clone(), raw.clone())?;
        let mut result = Poly::new();
        for t in &ts {
            let m = self.term(t);
            self.law(
                "negate_as_product",
                vec![m.clone()],
                neg(m.clone()),
                mul(num(-1), m.clone()),
            )?;
            let negative = self.multiply_terms(
                &Term {
                    keys: vec![],
                    coefficient: BigInt::from(-1),
                },
                t,
            )?;
            self.known(neg(m), self.term(&negative))?;
            result.insert(negative.keys, negative.coefficient);
        }
        let target = self.expression(&result);
        self.known(raw, target.clone())?;
        self.known(input, target.clone())?;
        Ok(Normal {
            poly: result,
            expression: target,
        })
    }
    /// Follow the same Integer nodes that passed the shape check. Aliases,
    /// lexical lets and state selectors have already been resolved. Only
    /// opaque leaves need a spelling from the current proof.
    fn normalize(&mut self, term: &SharedIntegerTerm) -> Result<(Expr, Normal), ClickError> {
        self.charge(1)?;
        if let Some((operand, poly)) = self.memo.get(&term.id()).cloned() {
            return Ok((
                operand,
                Normal {
                    expression: self.expression(&poly),
                    poly,
                },
            ));
        }
        if self.depth >= 256 {
            return Err(self
                .proof
                .step_error("Integer algebra source depth bound reached"));
        }
        self.depth += 1;
        let e;
        let out = match term.node() {
            IntegerNode::Binary(op @ (IntOp::Add | IntOp::Subtract), left, right) => {
                let (x, a) = self.normalize(&left)?;
                let (y, mut b) = self.normalize(&right)?;
                let combine = if op == IntOp::Subtract { subtract } else { add };
                e = combine(x, y);
                let source = combine(a.expression.clone(), b.expression.clone());
                self.known(e.clone(), source.clone())?;
                if op == IntOp::Subtract {
                    self.known(
                        source.clone(),
                        add(a.expression.clone(), neg(b.expression.clone())),
                    )?;
                    b = self.negative(b)?;
                }
                let input = add(a.expression.clone(), b.expression.clone());
                self.known(source, input.clone())?;
                let terms = Self::terms(&a.poly)
                    .into_iter()
                    .chain(Self::terms(&b.poly))
                    .collect();
                self.collect(input, terms)?
            }
            IntegerNode::Negate(child) => {
                let (x, a) = self.normalize(&child)?;
                e = neg(x);
                self.known(e.clone(), neg(a.expression.clone()))?;
                self.negative(a)?
            }
            IntegerNode::Binary(IntOp::Multiply, left, right) => {
                let (x, a) = self.normalize(&left)?;
                let (y, b) = self.normalize(&right)?;
                e = mul(x, y);
                let raw = mul(a.expression.clone(), b.expression.clone());
                self.known(e.clone(), raw.clone())?;
                let scalar = |n: &Normal, value: i64| {
                    n.poly.len() == 1 && n.poly.get(&Vec::new()) == Some(&BigInt::from(value))
                };
                if a.poly.is_empty() || b.poly.is_empty() {
                    self.collect(raw, vec![])?
                } else if scalar(&a, 1) {
                    self.known(raw, b.expression.clone())?;
                    b
                } else if scalar(&b, 1) {
                    self.known(raw, a.expression.clone())?;
                    a
                } else if scalar(&a, -1) {
                    self.multiply_by_minus_one(b, true)?
                } else if scalar(&b, -1) {
                    self.multiply_by_minus_one(a, false)?
                } else {
                    self.charge(a.poly.len().saturating_mul(b.poly.len()))?;
                    let expanded = self.distribute(a.expression, b.expression)?;
                    let mut terms = Vec::new();
                    let mut raw_terms = Vec::new();
                    for x in Self::terms(&a.poly) {
                        for y in Self::terms(&b.poly) {
                            raw_terms.push(mul(self.term(&x), self.term(&y)));
                            terms.push(self.multiply_terms(&x, &y)?);
                        }
                    }
                    let pairs = sum(raw_terms);
                    self.known(expanded.clone(), pairs.clone())?;
                    let normalized = sum(terms.iter().map(|t| self.term(t)));
                    self.known(pairs.clone(), normalized.clone())?;
                    let result = self.collect(normalized.clone(), terms)?;
                    self.record(
                        raw.clone(),
                        result.expression.clone(),
                        Reason::Rewrites(vec![
                            Identity(raw, expanded.clone()),
                            Identity(expanded, pairs.clone()),
                            Identity(pairs, normalized.clone()),
                            Identity(normalized, result.expression.clone()),
                        ]),
                    )?;
                    result
                }
            }
            _ => {
                e = if let Some(n) = term.as_constant() {
                    num(n.clone())
                } else {
                    Expr {
                        term: term.clone(),
                        surface: self.proof.integer_operand_spelling(term).ok_or_else(|| {
                            self.proof
                                .step_error("no spelling for an Integer algebra operand")
                        })?,
                    }
                };
                // Value-preserving widenings share one atom. Keep the original
                // observation for the explicit equation proving that bridge.
                let term = term.value_reading_or_self();
                let (key, c) = if let Some(c) = term.as_constant() {
                    (vec![], c.clone())
                } else {
                    let next = self.atoms.len();
                    let index = *self.atom_indices.entry(term.id()).or_insert(next);
                    if index == next {
                        self.atoms.push((term.clone(), e.clone()));
                    }
                    (vec![index], BigInt::one())
                };
                let mut poly = Poly::new();
                if !c.is_zero() {
                    poly.insert(key, c);
                }
                Normal {
                    expression: self.expression(&poly),
                    poly,
                }
            }
        };
        self.known(e.clone(), out.expression.clone())?;
        self.memo.insert(term.id(), (e.clone(), out.poly.clone()));
        self.depth -= 1;
        Ok((e, out))
    }
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    pub(in crate::surface::proof) fn try_integer_algebra(
        input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_integer_algebra");
        let Some(original_goal) = input.goal() else {
            return Ok(None);
        };
        let mut goal = original_goal;
        let mut negative = false;
        while let Proposition::Not(body) = goal {
            negative = !negative;
            goal = body;
        }
        let Some((operator, operands, truth)) = goal.written_integer_comparison() else {
            return Ok(None);
        };
        if input
            .goal()
            .is_some_and(crate::kernel::proof::fact_reasoning::computes_leaf)
        {
            return input.driver().apply_step(ProofStep::CloseByFact).map(Some);
        }
        // Only inspect the written mathematical arithmetic spine; opaque values
        // keep their meaning and domain. Exact additive leaves need no planner;
        // value-preserving widenings first need their explicit known equations.
        let [a, b] = &operands;
        let mut pending = Vec::from(operands.clone());
        let mut seen = std::collections::HashSet::new();
        let mut requires_expansion = false;
        while let Some(term) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return Ok(None);
            }
            if !seen.insert(term.id()) {
                continue;
            }
            match term.node() {
                IntegerNode::Binary(IntOp::Multiply, ..) => {
                    requires_expansion = true;
                    break;
                }
                IntegerNode::Binary(IntOp::Add | IntOp::Subtract, a, b) => pending.extend([a, b]),
                IntegerNode::Negate(a) => pending.push(a),
                _ if term
                    .observation_value_reading()
                    .is_some_and(|read| !read.same_node(&term)) =>
                {
                    requires_expansion = true;
                    break;
                }
                _ => {}
            }
        }
        if !requires_expansion {
            return Ok(None);
        }
        let mut shapes = std::collections::HashMap::new();
        let Some(left_shape) = symbolic_shape(a, 0, &mut shapes) else {
            return Ok(None);
        };
        let Some(right_shape) = symbolic_shape(b, 0, &mut shapes) else {
            return Ok(None);
        };
        if left_shape
            .iter()
            .filter(|(keys, _)| !keys.is_empty())
            .ne(right_shape.iter().filter(|(keys, _)| !keys.is_empty()))
        {
            return Ok(None);
        }
        let mut algebra = Algebra {
            proof: input,
            atoms: Vec::new(),
            atom_indices: std::collections::HashMap::new(),
            steps: vec![],
            memo: std::collections::HashMap::new(),
            depth: 0,
        };
        let Some((left, a)) = attempt::candidate_outcome(algebra.normalize(a))? else {
            return Ok(None);
        };
        let Some((right, b)) = attempt::candidate_outcome(algebra.normalize(b))? else {
            return Ok(None);
        };
        if a.poly
            .iter()
            .filter(|(k, _)| !k.is_empty())
            .ne(b.poly.iter().filter(|(k, _)| !k.is_empty()))
        {
            return Ok(None);
        }
        let ac = a.poly.get(&Vec::new()).cloned().unwrap_or_default();
        let bc = b.poly.get(&Vec::new()).cloned().unwrap_or_default();
        let holds = match operator {
            Op::Equal => ac == bc,
            Op::NotEqual => ac != bc,
            Op::LessEqual => ac <= bc,
            Op::LessThan => ac < bc,
            Op::GreaterEqual => ac >= bc,
            Op::GreaterThan => ac > bc,
        };
        if holds != (truth != negative) {
            return Ok(None);
        }

        let mut proof = input.clone();
        for (claim, reason) in algebra.steps {
            if proof.focused_discharged() {
                break;
            }
            proof = super::super::without_implicit_solve(|| {
                match reason {
                    Reason::Law(name, args) => {
                        let mut domains = integer_composition::operand_domains(
                            args.iter()
                                .map(|arg| (arg.term.clone(), &arg.surface))
                                .collect(),
                        )?;
                        // Supply just established machine domains to pure laws.
                        // A quotient's nonzero divisor is always explicit.
                        domains.retain(|domain| {
                            matches!(
                                domain.spelling,
                                SyntaxProposition::Comparison {
                                    operator: ComparisonOperator::NotEqual,
                                    ..
                                }
                            ) || (matches!(input.context.as_ref(), ProofContext::Pure(_))
                                && input.facts().listed_premise_available(
                                    &domain.kernel,
                                    &[],
                                    false,
                                ))
                        });
                        let law = integer_composition::integer_law(name, args, domains);
                        prove_generated_claim(&proof, claim, Some(law)).map(|(next, _)| next)
                    }
                    Reason::Rewrites(rewrites) => {
                        let mut scope = proof
                            .driver()
                            .open_have_kernel(claim.kernel, claim.spelling)?;
                        for identity in rewrites.into_iter().filter_map(Identity::citation) {
                            if scope.is_complete() {
                                break;
                            }
                            scope = scope.driver().apply_cited_rewrite(&identity)?;
                        }
                        if !scope.is_complete() {
                            scope = scope.driver().apply_step(ProofStep::CloseByFact)?;
                        }
                        scope.join()
                    }
                }
            })?;
        }
        for identity in [Identity(left, a.expression), Identity(right, b.expression)] {
            if proof.focused_discharged() {
                break;
            }
            if let Some(fact) = identity.citation() {
                proof = super::super::without_implicit_solve(|| {
                    proof.driver().apply_cited_rewrite(&fact)
                })?;
            }
        }
        if !proof.focused_discharged() {
            proof = proof.driver().apply_step(ProofStep::CloseByFact)?;
        }
        Ok(Some(proof))
    }
}

#[cfg(test)]
mod tests {
    #[cfg(not(feature = "fast-gate"))]
    use crate::surface::{
        expand_c_claim_source_by_label, verify_c_sources, without_implicit_solve,
    };
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: coefficient/polynomial/quotient expansion with search disabled on replay"]
    fn integer_algebra_and_quotient_shifts_expand_without_normalize() {
        let mut failures = Vec::new();
        for source in [
            "theorem bridge(x:Integer,y:Integer) { ensures 3*(x+y)-2*x == x+3*y by close(); }",
            "theorem bridge(x:Integer) { ensures 2*(x+1) == 2*x+2 by close(); }",
            "theorem bridge(x:Integer,y:Integer) { ensures -(-2*x+3*y)+4*y == 2*x+y by close(); }",
            "theorem bridge(a:Integer,b:Integer) { ensures (a+b)*(a-b) == a*a-b*b by close(); }",
            "theorem bridge(a:Integer,b:Integer,c:Integer) { ensures (a*b)*c == c*(b*a) by close(); }",
            "theorem bridge(x:Integer) { ensures 123456789012345678901234567890*x + x == 123456789012345678901234567891*x by close(); }",
            "theorem bridge(x:int32) { ensures 3*to_integer(x)-to_integer(x) == 2*to_integer(x) by close(); }",
            "function f(x:Integer)->Integer {x+1} theorem bridge(x:Integer) { ensures 3*f(x)-f(x) == 2*f(x) by close(); }",
            "theorem bridge(x:Integer,k:Integer) { requires 0<=x; requires 0<=k; ensures truncating_quotient(x+3*k,3)==truncating_quotient(x,3)+k by {deduce(0<=x,0<=k);} }",
            "theorem bridge(x:Integer,k:Integer) { requires 0<=x; requires 0<=k; ensures k+truncating_quotient(x,3)==truncating_quotient(k*3+x,3) by {deduce(0<=x,0<=k);} }",
            "theorem bridge(x:Integer,k:Integer) { requires 0<=x; requires 0<=k; ensures k+truncating_quotient(x,3)==truncating_quotient(k*3+x,3) by close(); }",
            "theorem bridge(x:Integer,k:Integer) { requires 0<=x; requires 0<=k; ensures truncating_quotient(x+3*k,3)==truncating_quotient(x,3)+k; }",
        ] {
            let check = (|| -> Result<(), String> {
                verify_c_sources(source, &[]).map_err(|e| e.message().to_owned())?;
                let expanded = expand_c_claim_source_by_label(
                    source,
                    &[],
                    &crate::surface::claim_labels::claim(source, &[], "ensures"),
                )
                .map_err(|e| e.message().to_owned())?;
                if expanded.contains("normalize(") || expanded.contains("solve(") {
                    return Err(expanded);
                }
                without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                    .map_err(|e| format!("{}\n{expanded}", e.message()))?;
                Ok(())
            })();
            if let Err(e) = check {
                failures.push(format!("{source}\n{e}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
        // Native bridge leaves retain their independent compatibility paths.
        // This regression checks that algebra analysis keeps their domains.
        let native = "theorem bridge(i:int32,len:int32) { requires 0<=i; requires i<len; ensures to_integer(i)<=to_integer(i+1) by {deduce(0<=i,i<len);} }";
        verify_c_sources(native, &[]).unwrap();
        let expanded = crate::surface::claim_labels::expand_claim(native, &[], "ensures");
        without_implicit_solve(|| verify_c_sources(&expanded, &[])).unwrap();

        for source in [
            "theorem bad(x:Integer,y:Integer) { ensures (x+y)*(x-y)==x*x+y*y by close(); }",
            "theorem bad(x:Integer,y:Integer) { requires x==y; ensures 3*x==3*y by {deduce();} }",
            "theorem bad(x:Integer,k:Integer) {requires 0<=x;requires 0<=k; ensures truncating_quotient(x+3*k,3)==truncating_quotient(x,3)+k by {deduce(0<=k);} }",
            "theorem bad(x:Integer,k:Integer) {requires 0<=x;requires 0<=k; ensures truncating_quotient(x+3*k,3)==truncating_quotient(x,3)+k by {deduce(0<=x);} }",
        ] {
            assert!(verify_c_sources(source, &[]).is_err(), "{source}");
        }
    }
}
