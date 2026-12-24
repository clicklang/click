//! Relational proof for a pair of disjoint byte spans. The right-hand
//! view is immutable. Every range in a state relates that state's left
//! span to the entry version of the right span, at the same offsets.
//! There is no numeric observation of a fragment and no write history.
use super::{
    BindingName, MachineIntegerType, ProgramExpression as E, ProgramFunction,
    ProgramStatement as S, ProgramType, RepresentationCopyEffect,
};
use std::collections::BTreeMap;

// Endpoints are a constant displacement from zero, the extent, or a
// fresh universally quantified position. All machine operations used as
// endpoints must separately prove that their result is in [0,extent].
#[derive(Clone, Copy, Debug)]
struct Point(usize, i128);
const ZERO: Point = Point(0, 0);
const END: Point = Point(1, 0);
const FRESH: Point = Point(2, 0);

impl Point {
    fn shift(self, n: i128) -> Self {
        Self(self.0, self.1 + n)
    }
}

/// Upper bounds on differences between the three bases. Closure is fixed
/// size and only needed when adding an assumption, never per copied byte.
#[derive(Clone, Copy)]
struct Bounds([[i128; 3]; 3]);
impl Bounds {
    fn new() -> Self {
        let max = u64::MAX as i128;
        Self([[0, 0, 0], [max, 0, max], [max, max, 0]])
    }
    fn assume(&mut self, a: Point, b: Point) {
        self.0[a.0][b.0] = self.0[a.0][b.0].min(b.1 - a.1);
        for k in 0..3 {
            for i in 0..3 {
                for j in 0..3 {
                    self.0[i][j] = self.0[i][j].min(self.0[i][k] + self.0[k][j]);
                }
            }
        }
    }
    fn le(&self, a: Point, b: Point) -> bool {
        self.0[a.0][b.0] <= b.1 - a.1
    }
    fn eq(&self, a: Point, b: Point) -> bool {
        self.le(a, b) && self.le(b, a)
    }
    fn valid(&self, range: Span) -> bool {
        self.le(ZERO, range.0) && self.le(range.0, range.1) && self.le(range.1, END)
    }
}

#[derive(Clone, Copy, Debug)]
struct Span(Point, Point);
impl Span {
    fn slice(self, part: Self, b: &Bounds) -> Option<Self> {
        (b.valid(part) && (b.eq(part.0, part.1) || b.le(self.0, part.0) && b.le(part.1, self.1)))
            .then_some(part)
    }
    fn join(self, next: Self, b: &Bounds) -> Option<Self> {
        (b.valid(self) && b.valid(next) && b.eq(self.1, next.0)).then_some(Self(self.0, next.1))
    }
    // A store invalidates overlapping evidence. Keep a proved disjoint
    // slice. With one selected span we can forget the rest conservatively.
    fn frame(self, write: Self, b: &Bounds) -> Self {
        if b.le(self.1, write.0) || b.le(write.1, self.0) {
            return self;
        }
        self.slice(Self(self.0, write.0), b)
            .filter(|left| !b.eq(left.0, left.1))
            .or_else(|| self.slice(Self(write.1, self.1), b))
            .unwrap_or(Self(ZERO, ZERO))
    }
    fn store(self, at: Point, fragment: Option<Point>, b: &Bounds) -> Option<Self> {
        let byte = Self(at, at.shift(1));
        if !b.valid(byte) {
            return None;
        }
        if fragment.is_some_and(|p| b.eq(p, at)) {
            // The new singleton is an equality in the post-store state.
            // Replacing an equal subrange leaves the whole range equal.
            if self.slice(byte, b).is_some() {
                return Some(self);
            }
            let framed = self.frame(byte, b);
            return Some(
                framed
                    .join(byte, b)
                    .or_else(|| byte.join(framed, b))
                    .unwrap_or(byte),
            );
        }
        Some(self.frame(byte, b))
    }
}

#[derive(Clone, Copy)]
enum Local {
    Index(Option<Point>),
    Byte(Option<Point>),
}

struct Pair<'a> {
    dst: &'a BindingName,
    src: &'a BindingName,
    extent: &'a BindingName,
}

struct State {
    returned: bool,
    bounds: Bounds,
    known: Span,
    locals: BTreeMap<BindingName, Local>,
    names: BTreeMap<String, BindingName>,
}

fn literal(e: &E) -> Option<i128> {
    if !matches!(e, E::Value(_)) {
        return None;
    }
    if let Some(word) = e.machine_word(MachineIntegerType::Int32) {
        let n = word.word32_constant()?;
        return Some(i32::try_from(n).ok()?.into());
    }
    Some(
        e.machine_word(MachineIntegerType::UInt64)?
            .uint64_constant()?
            .into(),
    )
}

impl State {
    fn new() -> Self {
        Self {
            returned: false,
            bounds: Bounds::new(),
            known: Span(ZERO, ZERO),
            locals: BTreeMap::new(),
            names: BTreeMap::new(),
        }
    }
    fn index(&self, p: &Pair, e: &E) -> Option<Point> {
        match e {
            E::Variable(x) if x == p.extent => Some(END),
            E::Variable(x) => match self.locals.get(x)? {
                Local::Index(v) => *v,
                _ => None,
            },
            E::Value(_) => Some(ZERO.shift(literal(e)?)),
            E::Add(a, b) | E::Subtract(a, b) if matches!(a.as_ref(), E::Variable(_)) => {
                let delta = literal(b)?;
                let v = self.index(p, a)?.shift(if matches!(e, E::Add(..)) {
                    delta
                } else {
                    -delta
                });
                self.bounds.valid(Span(v, v)).then_some(v)
            }
            _ => None,
        }
    }
    fn load(&self, p: &Pair, e: &E) -> Option<Option<Point>> {
        match e {
            E::Index(base, i) if matches!(base.as_ref(), E::Variable(x) if x==p.src) => {
                let at = self.index(p, i)?;
                self.bounds.valid(Span(at, at.shift(1))).then_some(Some(at))
            }
            E::Variable(x) => match self.locals.get(x)? {
                Local::Byte(value) => Some(*value),
                _ => None,
            },
            E::Value(_) => Some(None),
            _ => None,
        }
    }

    fn endpoint(&self, p: &Pair, name: &str) -> Option<Point> {
        if name == "0" {
            return Some(ZERO);
        }
        if p.extent.source_spelling() == Some(name) {
            return Some(END);
        }
        match self.locals.get(self.names.get(name)?)? {
            Local::Index(v) => *v,
            _ => None,
        }
    }
    fn interval(&self, p: &Pair, [a, b, lo, hi]: &[String; 4]) -> Option<Span> {
        let d = p.dst.source_spelling()?;
        let s = p.src.source_spelling()?;
        if !((a == d && b == s) || (a == s && b == d)) {
            return None;
        }
        Some(Span(self.endpoint(p, lo)?, self.endpoint(p, hi)?))
    }

    // Split a pure comparison into its true and false assumptions. Strict
    // comparison uses mathematical successor, never a wrapped machine add.
    fn guard(&self, p: &Pair, e: &E) -> Option<(Bounds, Bounds)> {
        let (a, b, strict) = match e {
            E::LessThan(a, b) | E::GreaterThan(b, a) => (a, b, true),
            E::LessEqual(a, b) | E::GreaterEqual(b, a) => (a, b, false),
            _ => return None,
        };
        let a = self.index(p, a)?;
        let b = self.index(p, b)?;
        let mut yes = self.bounds;
        let mut no = self.bounds;
        yes.assume(a.shift(i128::from(strict)), b);
        no.assume(b.shift(i128::from(!strict)), a);
        Some((yes, no))
    }

    // Establish the specified range at entry, forget all loop-carried
    // values, and introduce an arbitrary position in the invariant.
    // The same rule applies regardless of the direction or step size.
    fn induction(
        &mut self,
        p: &Pair,
        goal: &[String; 4],
        condition: &E,
        body: &S,
        update: Option<&S>,
    ) -> Option<()> {
        let entry = self.interval(p, goal)?;
        self.known.slice(entry, &self.bounds)?;
        let mut head = Self::new();
        for endpoint in &goal[2..] {
            if endpoint == "0" || Some(endpoint.as_str()) == p.extent.source_spelling() {
                continue;
            }
            let name = self.names.get(endpoint)?;
            if !head.locals.is_empty() && !head.locals.contains_key(name) {
                return None;
            }
            head.names.insert(endpoint.clone(), name.clone());
            head.locals.insert(name.clone(), Local::Index(Some(FRESH)));
        }
        let invariant = head.interval(p, goal)?;
        head.bounds.assume(ZERO, invariant.0);
        head.bounds.assume(invariant.0, invariant.1);
        head.bounds.assume(invariant.1, END);
        head.known = invariant;
        let (taken, exit) = head.guard(p, condition)?;
        let mut iteration = Self {
            returned: false,
            bounds: taken,
            known: invariant,
            locals: head.locals.clone(),
            names: head.names.clone(),
        };
        iteration.execute(p, body, true)?;
        if let Some(step) = update {
            iteration.execute(p, step, true)?;
        }
        iteration
            .known
            .slice(iteration.interval(p, goal)?, &iteration.bounds)?;
        head.bounds = exit;
        *self = head;
        Some(())
    }

    fn execute(&mut self, p: &Pair, statement: &S, in_loop: bool) -> Option<()> {
        crate::instrumentation::record_deterministic_work(1);
        if self.returned {
            return None;
        }
        match statement {
            S::Skip => (),
            S::Seq(seq) => {
                for s in seq.iter() {
                    self.execute(p, s, in_loop)?;
                }
            }
            S::Declare {
                name,
                program_type,
                volatile: false,
                initializer: None,
                zero_fill: None,
                ..
            } if name.local_id().is_some() => {
                let slot = if *program_type == ProgramType::UInt64 {
                    Local::Index(None)
                } else if *program_type == ProgramType::UInt8 {
                    Local::Byte(None)
                } else {
                    return None;
                };
                let spelling = name.spelling()?;
                if [p.extent, p.dst, p.src]
                    .iter()
                    .any(|n| n.source_spelling() == Some(spelling))
                    || self
                        .names
                        .insert(spelling.into(), name.binding().clone())
                        .is_some()
                {
                    return None;
                }
                self.locals.insert(name.binding().clone(), slot);
            }
            S::Assign {
                name, expression, ..
            } => {
                let value = match self.locals.get(name)? {
                    Local::Index(_) => Local::Index(Some(self.index(p, expression)?)),
                    Local::Byte(_) => Local::Byte(self.load(p, expression)?),
                };
                self.locals.insert(name.clone(), value);
            }
            S::Store {
                pointer: E::Add(base, i),
                value,
            } if matches!(base.as_ref(),E::Variable(x) if x==p.dst) => {
                self.known =
                    self.known
                        .store(self.index(p, i)?, self.load(p, value)?, &self.bounds)?;
            }
            S::Loop {
                test,
                representation_invariant: Some(goal),
                body,
                update,
                backedge_target: None,
                natural_exit_target: None,
                ..
            } if !in_loop => {
                self.induction(p, goal, test.entry_condition()?, body, update.as_deref())?;
            }
            S::Return(E::Value(_) | E::Variable(_)) if !in_loop => self.returned = true,
            _ => return None,
        }
        Some(())
    }
}

pub(super) fn check_range_transfer(
    function: &ProgramFunction,
    effect: RepresentationCopyEffect,
) -> Result<(), &'static str> {
    if !effect.requires_initialized {
        return Err(
            "representation equality requires a forwarding call on the declared ranges without a stronger initialization requirement, or an initialized source for a byte loop",
        );
    }
    let parameter = |i: usize| function.parameters()[i].binding_name();
    let p = Pair {
        dst: parameter(effect.destination_argument),
        src: parameter(effect.source_argument),
        extent: parameter(effect.bytes_argument),
    };
    let mut state = State::new();
    state.execute(&p, function.body(), false).ok_or(
        "loop does not preserve the source fragment or lacks a supported representation invariant",
    )?;
    state
        .known
        .slice(Span(ZERO, END), &state.bounds)
        .ok_or("representation equality at exit does not cover the full destination range")?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_and_join_require_order_and_adjacency() {
        let mut bounds = Bounds::new();
        let whole = Span(ZERO, END);
        let left = Span(ZERO, FRESH);
        let right = Span(FRESH, END);
        assert!(whole.slice(left, &bounds).is_none());
        bounds.assume(FRESH.shift(1), END);
        let a = whole.slice(left, &bounds).unwrap();
        let b = whole.slice(right, &bounds).unwrap();
        assert!(a.join(b, &bounds).unwrap().slice(whole, &bounds).is_some());
        assert!(a.join(Span(FRESH.shift(1), END), &bounds).is_none());
        assert!(a.slice(Span(ZERO, FRESH.shift(1)), &bounds).is_none());
        assert!(whole.slice(Span(FRESH.shift(1), FRESH), &bounds).is_none());
    }

    #[test]
    fn overwriting_a_fragment_frames_only_the_remaining_slice() {
        let mut bounds = Bounds::new();
        bounds.assume(ZERO.shift(2), END);
        let whole = Span(ZERO, END);
        let tail = whole.store(ZERO, Some(ZERO.shift(1)), &bounds).unwrap();
        assert!(tail.slice(whole, &bounds).is_none());
        assert!(tail.slice(Span(ZERO.shift(1), END), &bounds).is_some());
        let restored = tail.store(ZERO, Some(ZERO), &bounds).unwrap();
        assert!(restored.slice(whole, &bounds).is_some());
    }
}
