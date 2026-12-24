//! Small identities over the integers, also valid modulo any M. Coefficients
//! are checked, and exceeding a local limit declines the rule. Unknown terms
//! keep their exact kernel identities. No division or cancellation of a
//! coefficient is valid in the modular interpretation.
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum ShiftCount {
    Literal(u8),
    Term(u64),
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Atom {
    /// One arbitrary unsigned format. Different parameters never share it.
    Bits,
    Modulus,
    /// The observation of a word of *this* format, in [0, M).
    Word(u64),
    /// Quotient and remainder retain the *ordered* pair of operands.
    /// Even the opaque zero-divisor result has the declared word type.
    Quotient(u64, u64),
    RightShift(u64, ShiftCount),
    Remainder(u64, u64),
    /// 2^k for a count whose range is checked when evaluating the shift.
    Power(u64),
    /// An unrelated Integer with no sign or size information.
    Other(u64),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Polynomial(BTreeMap<Vec<Atom>, i128>);

impl Polynomial {
    pub(super) fn constant(n: i128) -> Self {
        if n == 0 {
            Self::default()
        } else {
            Self(BTreeMap::from([(Vec::new(), n)]))
        }
    }

    pub(super) fn atom(atom: Atom) -> Self {
        Self(BTreeMap::from([(vec![atom], 1)]))
    }

    fn insert(&mut self, factors: Vec<Atom>, coefficient: i128) -> Option<()> {
        crate::instrumentation::record_deterministic_work(1);
        let total = self
            .0
            .get(&factors)
            .copied()
            .unwrap_or(0)
            .checked_add(coefficient)?;
        if total == 0 {
            self.0.remove(&factors);
        } else {
            self.0.insert(factors, total);
        }
        (self.0.len() <= 32).then_some(())
    }

    pub(super) fn plus(mut self, b: &Self) -> Option<Self> {
        for (factors, coefficient) in &b.0 {
            self.insert(factors.clone(), *coefficient)?;
        }
        Some(self)
    }

    pub(super) fn minus(mut self, b: &Self) -> Option<Self> {
        for (factors, coefficient) in &b.0 {
            self.insert(factors.clone(), coefficient.checked_neg()?)?;
        }
        Some(self)
    }

    pub(super) fn times(&self, b: &Self) -> Option<Self> {
        if self.0.len() * b.0.len() > 64 {
            return None;
        }
        let mut result = Self::default();
        for (a, m) in &self.0 {
            for (b, n) in &b.0 {
                if a.len() + b.len() > 8 {
                    return None;
                }
                let mut factors = a.clone();
                factors.extend_from_slice(b);
                factors.sort_unstable();
                result.insert(factors, m.checked_mul(*n)?)?;
            }
        }
        Some(result)
    }

    pub(super) fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// A lower bound valid across the entire family. First eliminate each
    /// word using 0 or M-1 according to its coefficient. Then use W >= 8,
    /// W <= 128 and M >= 256. No unrelated variable supplies a bound.
    /// Products of nonnegative factors can be dropped only when positive.
    pub(super) fn nonnegative(&self) -> bool {
        self.minimum().is_some_and(|n| n >= 0)
    }

    fn minimum(&self) -> Option<i128> {
        let (mut result, mut modulus) = (0_i128, 0_i128);
        for (factors, &n) in &self.0 {
            crate::instrumentation::record_deterministic_work(1);
            match factors.as_slice() {
                [] => result = result.checked_add(n)?,
                [Atom::Bits] => {
                    result = result.checked_add(n.checked_mul(if n > 0 { 8 } else { 128 })?)?
                }
                [Atom::Modulus] => modulus = modulus.checked_add(n)?,
                [Atom::Power(_)] if n > 0 => result = result.checked_add(n)?,
                [
                    Atom::Word(_)
                    | Atom::Power(_)
                    | Atom::Quotient(_, _)
                    | Atom::RightShift(_, _)
                    | Atom::Remainder(_, _),
                ] if n < 0 => {
                    modulus = modulus.checked_add(n)?;
                    result = result.checked_sub(n)?;
                }
                _ if n > 0 && !factors.iter().any(|f| matches!(f, Atom::Other(_))) => {}
                _ => return None,
            }
        }
        if modulus < 0 {
            return None;
        }
        result.checked_add(modulus.checked_mul(256)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Polynomial as P;

    #[test]
    fn ranges_use_only_unsigned_atoms_and_do_not_wrap_coefficients() {
        let x = P::atom(Atom::Word(17));
        let y = P::atom(Atom::Word(18));
        let maximum = P::atom(Atom::Modulus).minus(&P::constant(1)).unwrap();
        assert!(maximum.clone().minus(&x).unwrap().nonnegative());
        assert!(
            !maximum
                .clone()
                .minus(&x)
                .unwrap()
                .minus(&y)
                .unwrap()
                .nonnegative()
        );
        assert!(!P::atom(Atom::Other(17)).nonnegative());
        assert!(
            !x.clone()
                .minus(&P::atom(Atom::Other(17)))
                .unwrap()
                .is_zero()
        );
        let huge = P::constant(i128::MAX);
        assert!(huge.clone().plus(&P::constant(1)).is_none());
        assert!(huge.times(&P::constant(2)).is_none());
        assert!(x.minus(&P::constant(i128::MIN)).is_none());
        assert!(!maximum.times(&huge).unwrap().nonnegative());
    }
}
