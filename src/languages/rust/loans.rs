//! A returned loan has one description from its opening contract to its
//! expiry. The result shape determines which descriptions apply and where
//! to find each returned handle. MIR blocks and caller step IDs stay local.
use super::{names, schema::Type, standard_library::LoanObserver};
use std::sync::Arc;

/// The value of an argument to the operation opening a returned loan.
/// Both the contract and the expiry call use this same substitution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoanInput {
    Parameter(usize),
    Usize(u64),
    /// The observer's value on the parameter's referent at entry.
    Observed {
        receiver: usize,
        observer: LoanObserver,
    },
    Computed(Arc<LoanCalculation>),
}

/// A pure expression over the values captured at the call boundary.
/// The definition still executes and proves the Rust panic checks.
#[derive(Debug, PartialEq, Eq)]
pub struct LoanCalculation {
    pub operator: LoanOperator,
    pub left: LoanInput,
    pub right: LoanInput,
    // Bound the size *after* substitution, before writing either tree.
    depth: usize,
    operations: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoanOperator {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
}

// The contract spells every operation in parentheses. As with composed
// generic types, bound both nesting and expansion (e.g. repeated f(i+i)).
pub(super) const MAX_DEPTH: usize = 16;
pub(super) const MAX_OPERATIONS: usize = 512;
pub(super) const TOO_LARGE: &str =
    "unsupported Rust construct: computed loan argument exceeds the expression limit";

impl LoanInput {
    pub(super) fn binary(operator: LoanOperator, left: Self, right: Self) -> Result<Self, String> {
        let size = |arg: &Self| match arg {
            Self::Computed(expr) => (expr.depth, expr.operations),
            _ => (0, 0),
        };
        let (ld, ln) = size(&left);
        let (rd, rn) = size(&right);
        let depth = 1 + ld.max(rd);
        let operations = 1 + ln + rn;
        if depth > MAX_DEPTH || operations > MAX_OPERATIONS {
            return Err(TOO_LARGE.into());
        }
        Ok(Self::Computed(Arc::new(LoanCalculation {
            operator,
            left,
            right,
            depth,
            operations,
        })))
    }
}

/// Which origins expire together. Siblings from one split can form a
/// whole result. Independent fields each keep their own path, which can
/// skip non-borrowing data. A boolean choice expires only its selected arm.
#[derive(Clone, Debug)]
pub enum LoanResult<T = ReturnedLoan> {
    Whole(T),
    Fields(Vec<T>),
    Choice { guard: usize, arms: [T; 2] },
}

/// How to recover the value expected by an opening contract and its
/// expiry from the actual return value. The empty path is the identity.
/// A field projects unconditionally. A variant projects only on a hit,
/// and any miss rebuilds the empty case of the original loan.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LoanPath {
    pub steps: Vec<LoanStep>,
    pub carrier: Option<LoanCarrier>,
}

impl LoanPath {
    /// Independent product loans are kept in this order.
    pub(super) fn field(&self) -> Option<usize> {
        match self.steps.first() {
            Some(LoanStep::Field { index, .. }) => Some(*index),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoanStep {
    Field {
        arity: usize,
        index: usize,
    },
    Variant {
        /// The logical name used in a match, independent of the particular
        /// type arguments at which a caller instantiates this wrapper.
        datatype: String,
        variants: Arc<[(String, usize)]>,
        selected: usize,
        index: usize,
    },
}

/// The original loan's result type, before its payload was put in a
/// different aggregate. A miss never evaluates a field projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanCarrier {
    pub instance: String,
    pub datatype: String,
    /// A leaf reference needs the original constructor. A field already
    /// holding the complete opening result passes through unchanged.
    pub present: Option<String>,
    pub absent: String,
}

impl<T> LoanResult<T> {
    pub(super) fn members(&self) -> &[T] {
        match self {
            Self::Whole(loan) => std::slice::from_ref(loan),
            Self::Fields(fields) => fields,
            Self::Choice { arms, .. } => arms,
        }
    }

    pub(super) fn map<U>(self, mut f: impl FnMut(T) -> U) -> LoanResult<U> {
        match self {
            Self::Whole(loan) => LoanResult::Whole(f(loan)),
            Self::Fields(fields) => LoanResult::Fields(fields.into_iter().map(f).collect()),
            Self::Choice { guard, arms } => LoanResult::Choice {
                guard,
                arms: arms.map(f),
            },
        }
    }
}

impl LoanResult {
    /// Shared alternatives have one common receiver and projection.
    /// A conditional transfer needs explicit resources for the selected
    /// loan and the untouched owners. Never emit both arms unconditionally.
    pub fn contract_bindings(&self) -> impl Iterator<Item = &ReturnedLoan> {
        let bindings = match self {
            Self::Choice { arms, .. } if arms[0].snapshot().is_some() => &[][..],
            Self::Choice { arms, .. } => &arms[..1],
            _ => self.members(),
        };
        bindings.iter()
    }
}

/// The receiver of the originating method and the remaining explicit
/// arguments are expressed in the current function's entry parameters.
/// Neither the opening nor the expiry needs to retrace a wrapper.
#[derive(Clone, Debug)]
pub struct ReturnedLoan {
    pub operation: String,
    pub path: LoanPath,
    pub receiver: usize,
    pub arguments: Vec<LoanInput>,
    pub backing: LoanBacking,
    pub expiry: LoanExpiry,
    /// The original call is the only effect on the entire forwarding path.
    pub transparent: bool,
}

/// Where the loan gets the storage it must restore. An inherited pointer
/// is a hidden argument at both opening and expiry. A detached item can
/// outlive its cursor's address, so only its expiry can use the parent.
#[derive(Clone, Debug)]
pub enum LoanBacking {
    Shared,
    Mutable,
    Inherited(Type),
    Detached,
    DetachedMut(Type),
}

/// A range can change handles while its original receiver stays borrowed.
#[derive(Clone, Debug)]
pub enum LoanExpiry {
    WithResult(String),
    WithoutResult(String),
}

impl LoanExpiry {
    pub(super) fn name(&self) -> &str {
        match self {
            Self::WithResult(name) | Self::WithoutResult(name) => name,
        }
    }

    pub(super) fn uses_result(&self) -> bool {
        matches!(self, Self::WithResult(_))
    }
}

impl ReturnedLoan {
    /// Specialize the opening and companion together. A projection can
    /// change the operation (e.g. from a split to a single half).
    pub(super) fn specialize(&mut self, mut operation: String, element: &str) {
        let mut companion = operation.clone();
        names::push_path_segment(&mut companion, "on_expiry");
        names::push_type_argument(&mut companion, element);
        names::push_type_argument(&mut operation, element);
        self.operation = operation;
        match &mut self.expiry {
            LoanExpiry::WithResult(name) | LoanExpiry::WithoutResult(name) => *name = companion,
        }
    }

    pub fn inputs(&self) -> impl DoubleEndedIterator<Item = LoanInput> + '_ {
        std::iter::once(LoanInput::Parameter(self.receiver)).chain(self.arguments.iter().cloned())
    }

    pub(super) fn snapshot(&self) -> Option<usize> {
        matches!(
            self.backing,
            LoanBacking::Mutable | LoanBacking::DetachedMut(_)
        )
        .then_some(self.receiver)
    }

    pub(super) fn detached(&self) -> bool {
        matches!(
            self.backing,
            LoanBacking::Detached | LoanBacking::DetachedMut(_)
        )
    }

    pub(super) fn parent_type(&self) -> Option<&Type> {
        match &self.backing {
            LoanBacking::Inherited(ty) | LoanBacking::DetachedMut(ty) => Some(ty),
            _ => None,
        }
    }

    pub(super) fn forwardable(&self) -> bool {
        matches!(self.backing, LoanBacking::Shared | LoanBacking::Mutable)
    }
}
