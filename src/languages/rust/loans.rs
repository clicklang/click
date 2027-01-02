//! A returned loan has one description from its opening contract to its
//! expiry. The result shape determines which descriptions apply and where
//! to find each returned handle. MIR blocks and caller step IDs stay local.
use super::{names, schema::Type, standard_library::LoanObserver};
use std::sync::Arc;

/// The opening named by a program contract. Bind arguments to parameter
/// positions before importing an opaque function, whose compiler signature
/// need not contain the source parameter names. The library supplies the
/// backing, permissions and expiry. No compiler block belongs here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanOpening {
    pub target: LoanTarget,
    pub call: LoanCall,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanCall {
    pub operation: String,
    pub inputs: Vec<LoanInput>,
}

/// The method's result can travel as one value or as all the components
/// of a product. A child's receiver is the corresponding parent component.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoanTarget {
    Result,
    Field(usize),
    Product(Vec<LoanComponent<LoanCall>>),
}

/// An interface with no loan still fixes the contract. Inference is
/// available only to a local definition absent from this map.
pub type LoanDeclarations =
    Arc<std::collections::BTreeMap<String, Option<LoanResult<LoanOpening>>>>;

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
    pub fn binary(operator: LoanOperator, left: Self, right: Self) -> Result<Self, String> {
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoanResult<T = ReturnedLoan> {
    Whole(T),
    Fields(Vec<T>),
    Choice { guard: usize, arms: [T; 2] },
}

/// Exactly one recipe recovers the value expected by the opening
/// contract and its expiry. An independent loan follows one path. A
/// product opening must recover all its components before expiring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LoanProjection {
    Path(LoanPath),
    Product(Box<LoanProduct>),
}

impl Default for LoanProjection {
    fn default() -> Self {
        Self::Path(LoanPath::default())
    }
}

impl LoanProjection {
    pub(super) fn first_field(&self) -> Option<usize> {
        match self {
            Self::Path(path) => Some(path.fields.first()?.index),
            Self::Product(_) => None,
        }
    }

    pub(super) fn product(&self) -> Option<&LoanProduct> {
        match self {
            Self::Product(product) => Some(product),
            Self::Path(_) => None,
        }
    }
}

/// A field projects unconditionally. Any final match must be exhaustive
/// and carry the information needed to rebuild the opening's own type.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LoanPath {
    pub fields: Vec<LoanField>,
    pub variants: Option<Arc<LoanVariants>>,
}

impl LoanPath {
    pub fn field(arity: usize, index: usize) -> Self {
        Self {
            fields: vec![LoanField { arity, index }],
            variants: None,
        }
    }

    pub fn is_identity(&self) -> bool {
        self.fields.is_empty() && self.variants.is_none()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanField {
    pub arity: usize,
    pub index: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanVariants {
    pub nodes: Arc<[crate::kernel::ProjectionNode]>,
    pub carrier: LoanCarrier,
}

/// The original loan's result type, before its payload was put in a
/// different aggregate. A miss never evaluates a field projection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanEnum {
    pub instance: String,
    pub datatype: String,
}

pub type LoanCarrier = crate::kernel::ProjectionOutput<LoanEnum>;

impl<T> LoanResult<T> {
    pub(super) fn members_mut(&mut self) -> &mut [T] {
        match self {
            Self::Whole(loan) => std::slice::from_mut(loan),
            Self::Fields(fields) => fields,
            Self::Choice { arms, .. } => arms,
        }
    }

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
    /// One operation on one receiver can select its scalar inputs by the
    /// saved guard. Different exclusive protocols or owners need explicit
    /// conditional resources. Never emit both transfers unconditionally.
    pub fn contract_bindings(&self) -> impl Iterator<Item = &ReturnedLoan> {
        let bindings = match self {
            Self::Choice { arms: [a, b], .. }
                if a.snapshot().is_some()
                    && (a.receiver != b.receiver || a.operation != b.operation) =>
            {
                &[][..]
            }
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
    pub projection: LoanProjection,
    pub receiver: usize,
    pub arguments: Vec<LoanInput>,
    pub backing: LoanBacking,
    pub expiry: LoanExpiry,
    /// The original call is the only effect on the entire forwarding path.
    pub transparent: bool,
}

/// The components are in the opening operation's order. Each is either
/// returned under its new field number or lent once more to that field.
/// Only the child lends its result. The parent still expires once.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanProduct {
    pub arity: usize,
    pub components: Vec<LoanComponent>,
    pub handles: Type,
    pub snapshot: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoanComponent<T = Reborrow> {
    pub field: usize,
    pub child: Option<T>,
}

/// The receiver is the parent component. An inherited backing argument
/// comes from the same owner as the product's own expiry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reborrow {
    pub operation: String,
    pub arguments: Vec<LoanInput>,
    pub expiry: String,
    pub inherited: bool,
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

pub(super) fn specialize_operation(operation: &mut String, element: &str) -> String {
    let mut companion = operation.clone();
    names::push_path_segment(&mut companion, "on_expiry");
    names::push_type_argument(&mut companion, element);
    names::push_type_argument(operation, element);
    companion
}

impl ReturnedLoan {
    /// Specialize the opening and companion together. A projection can
    /// change the operation (e.g. from a split to a single half).
    pub(super) fn specialize(&mut self, mut operation: String, element: &str) {
        let companion = specialize_operation(&mut operation, element);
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
