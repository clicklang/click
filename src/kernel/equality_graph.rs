//! Trusted kernel equality graph.
//!
//! This graph is part of the trusted kernel. Kernel rules may accept its
//! equality answers directly in the current proof context; it does not emit
//! a separate proof or run proof search. Only established equalities may be
//! added. Branches clone persistent state so local assumptions do not leak.
//!
//! The supported fragment includes typed algebraic model equality,
//! constructor/pure-call congruence, constructor injectivity and distinctness, pointers, affine byte offsets, registered
//! same-state pointer loads, whole-offset equality, int32 addition,
//! unsigned division/remainder, bitwise XOR and same-state int32 loads,
//! plus uint64 equality with congruence over 64-bit arithmetic, bitwise
//! operations and same-state 64-bit loads. Mathematical Integer operations,
//! machine integer unary/binary operators, typed conversions and integer-valued
//! pure-call arguments use these same classes and indexed parent uses.
//! Pointer and offset queries are typed separately; the offset fragment only
//! supports stated equalities, offset addition and int32 scaling congruence. Pointer spelling
//! helpers serve legacy consumers and are not the general equality interface.
//!
//! The pointer fragment uses a persistent union-find with offsets.
//!
//! A pointer is a block and a byte offset, and its address is the block's
//! base address plus the offset. A true pointer equality `p == q` between
//! two blocks therefore states a relation between the two blocks' bases:
//! `base(p.block) = base(q.block) + (q.offset - p.offset)`. The index keeps
//! every block that such facts connect in one class, with each member's base
//! stated relative to the class representative:
//! `base(member) = base(representative) + delta`.
//!
//! Two pointers are then equal exactly when their blocks share a
//! representative and `delta + offset` normalizes to the same affine form on
//! both sides. That answers transitive chains (`a == b`, `b == c`) and
//! displaced spellings (`a + 8` against `c + 8`) with two lookups, with no
//! walk over the facts and no displacement rule. It is the pointer sort of
//! the equality closure described in `docs/internals/equality-closure.md`.
//!
//! Offsets are compared in an exact integer affine normal form: constants
//! folded, each scaled index an atom with its accumulated byte coefficient,
//! and each atom in the kernel's canonical term form, so a load and the load
//! variable naming it are one atom.
//! The form is exact integer arithmetic with overflow checked, so two offsets
//! with one normal form denote one integer under any reading of the offset,
//! wrapping or not. An offset whose arithmetic overflows the form is not
//! normalized, and a fact about it is not filed.
//!
//! The index is persistent and append-only. A union relabels every member of
//! the lighter class (blocks plus application uses), so member lookup is one
//! map access and each moved block/use is charged to a growing class. Affine
//! payload work is charged separately. Same-state load signatures propagate
//! merges iteratively through indexed parent uses, with no nesting cutoff. An
//! equality between two blocks already in one class adds no base relation.
//! An explicit equality of pointers in the same block instead joins their
//! whole offsets in the term classes.

use super::prelude::*;
use crate::kernel::machine_integer::comparison::native_comparison_from_integer_operands;
use crate::kernel::{BitvectorComparisonOp, MachineOperandView, OffsetTree, OffsetView};
use crate::kernel::{CompareRelation, IntegerComparisonOperator as Op, WrittenPointerEquality};

mod admitted;
#[cfg(test)]
mod algebraic_tests;
mod constant_queries;
#[cfg(test)]
mod constructor_match_tests;
mod evidence;
#[cfg(test)]
mod fact_congruence_tests;
mod input_queries;
mod inputs;
#[cfg(test)]
mod int32_addition_tests;
#[cfg(test)]
mod int32_load_tests;
#[cfg(test)]
mod int32_tests;
#[cfg(test)]
mod integer_tests;
#[cfg(test)]
mod ordinary_expression_tests;
#[cfg(test)]
mod pointer_call_tests;
#[cfg(test)]
mod scaled_int32_tests;
#[cfg(test)]
mod slice_application_tests;
#[cfg(test)]
mod storage_tests;
#[cfg(test)]
mod uint64_tests;
#[cfg(test)]
mod wide_pointer_tests;
mod wide_sources;
pub(in crate::kernel) use evidence::offset_evidence_pair;
pub use inputs::ReadEqualityCheckpoint;
pub(crate) use inputs::ReadEqualityDelta;
pub(in crate::kernel) use wide_sources::{NumericAddressConnectivity, NumericAddressOwners};
#[cfg(test)]
mod machine_relations_tests;
#[cfg(test)]
mod narrow_cast_tests;
#[cfg(test)]
mod narrow_tests;
#[cfg(test)]
mod object_type_tests;
mod pointer_distances;
mod pointer_facts;
mod separation;
#[cfg(test)]
mod separation_tests;
#[cfg(test)]
mod shared_index_tests;
mod terms;

/// A retained, interned machine atom. Equality and ordering use the stable
/// ID; the original term is retained for exact premise support and spelling
/// reconstruction.
#[derive(Clone)]
pub(in crate::kernel) struct MachineAtom(crate::kernel::SharedMachineIntegerTerm);

/// The product `x * K`, the index `x` and the stride `K` of a false `int32`
/// multiplication-overflow condition on `x` and a constant `K` from two to
/// `INT_MAX`, in either operand order: the byte offset of the product and
/// element `x` at stride `K` are then one exact offset.
///
/// Both offsets sign-extend before scaling, so they differ only where the
/// `int32` product wraps. `(char *)p + i * 4` keeps that byte offset when it
/// is formed (`docs/internals/raise-lower-principle.md#lowering-is-fact-stable`); this
/// is the relation that names it as element `i`. The terms are imported as
/// shared terms, so naming them attaches no spelling to an operand another
/// check holds in shared form. A constant-size match on the condition;
/// `None` for any other condition.
fn byte_product_offsets(
    operands: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<(
    crate::kernel::SharedMachineIntegerTerm,
    crate::kernel::SharedMachineIntegerTerm,
    i64,
)> {
    use crate::kernel::machine_integer::{Operation, representation};
    use crate::kernel::{IntegerTerm, MachineOperandView, SharedMachineIntegerTerm};
    let ty = MachineIntegerType::Int32;
    // Read the outer factors first. In particular, a no-overflow fact for
    // (x * K) * 1 says nothing about overflow in the inner multiplication.
    let (index, stride) = terms::byte_product_stride(operands)?;
    let [left, right] = operands.map(|operand| {
        let root = match operand {
            MachineOperandView::Shared(root) => root.with_machine_observation_type(ty),
        };
        SharedMachineIntegerTerm::from_shared(ty, root)
    });
    let factors = [left?, right?];
    let IntegerTerm::Machine(product) =
        representation::operation_observation(ty, Operation::Multiply, &factors[0], &factors[1])?
    else {
        return None;
    };
    Some((product, factors[index].clone(), stride))
}

mod machine_inputs;
use machine_inputs::with_graph_machine_operands;

impl MachineAtom {
    fn literal(ty: crate::kernel::MachineIntegerType, bits: u128) -> Self {
        Self(crate::kernel::SharedMachineIntegerTerm::literal(ty, bits))
    }

    pub(in crate::kernel) fn from_operand(
        ty: crate::kernel::MachineIntegerType,
        value: crate::kernel::MachineOperandView<'_>,
    ) -> Self {
        Self(value.retain(ty))
    }
    /// Numeric endpoint identity. Exact written carriers remain available via
    /// from_operand; indexed bounds use the same observation for both inputs.
    pub(in crate::kernel) fn from_numeric_operand(
        ty: crate::kernel::MachineIntegerType,
        value: crate::kernel::MachineOperandView<'_>,
    ) -> Self {
        match value {
            crate::kernel::MachineOperandView::Shared(root) => Self(
                crate::kernel::SharedMachineIntegerTerm::observe_shared_same_width(ty, root)
                    .or_else(|| {
                        crate::kernel::SharedMachineIntegerTerm::observe_shared(
                            ty,
                            root.with_machine_observation_type(ty),
                        )
                    })
                    .expect("typed numeric endpoint"),
            ),
        }
    }
    /// K1 gives an unsigned 32-bit literal the same class as the signed
    /// spelling of its low word.
    pub(in crate::kernel) fn operand_view(&self) -> crate::kernel::MachineOperandView<'_> {
        self.0.operand_view()
    }
    fn index_at(&self, carrier: MachineIntegerType) -> Option<SharedMachineIntegerTerm> {
        // Even an unsigned wide scale stores its index at Int64. The
        // offset node records the interpretation of those bits separately.
        let root = self.0.producer().with_machine_observation_type(carrier);
        SharedMachineIntegerTerm::from_shared(carrier, root)
    }
}
impl std::fmt::Debug for MachineAtom {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.id().fmt(f)
    }
}
impl PartialEq for MachineAtom {
    fn eq(&self, other: &Self) -> bool {
        self.0.id() == other.0.id()
    }
}
impl Eq for MachineAtom {}
impl PartialOrd for MachineAtom {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for MachineAtom {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.id().cmp(&other.0.id())
    }
}
impl std::hash::Hash for MachineAtom {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.id().hash(state);
    }
}

/// One atom of an affine offset: a quantity the normal form does not
/// decompose, with the numeric reading the offset term gives it.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in crate::kernel) enum OffsetAtom {
    /// A 64-bit offset variable.
    Variable(Variable),
    /// A 32-bit index, sign-extended.
    Int32(MachineAtom),
    /// A 64-bit index, signed or unsigned.
    Int64 { value: MachineAtom, unsigned: bool },
}

impl OffsetAtom {
    fn spelling_cmp(&self, other: &Self) -> std::cmp::Ordering {
        use OffsetAtom::*;
        let compare = |a: &MachineAtom, b: &MachineAtom| {
            crate::kernel::PredicateWord::from_operand(a.operand_view()).cmp(
                &crate::kernel::PredicateWord::from_operand(b.operand_view()),
            )
        };
        match (self, other) {
            (Variable(a), Variable(b)) => a.cmp(b),
            (Int32(a), Int32(b)) => compare(a, b),
            (
                Int64 {
                    value: a,
                    unsigned: au,
                },
                Int64 {
                    value: b,
                    unsigned: bu,
                },
            ) => compare(a, b).then(au.cmp(bu)),
            (Variable(_), _) | (Int32(_), Int64 { .. }) => std::cmp::Ordering::Less,
            _ => std::cmp::Ordering::Greater,
        }
    }
}

/// `constant + sum(coefficient * atom)` over exact integers, with no zero
/// coefficient stored.
#[derive(Clone, Debug, Default, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in crate::kernel) struct AffineOffset {
    constant: i128,
    terms: std::collections::BTreeMap<OffsetAtom, i128>,
}

impl AffineOffset {
    pub(in crate::kernel) fn constant(value: i128) -> Self {
        Self {
            constant: value,
            terms: std::collections::BTreeMap::new(),
        }
    }

    pub(in crate::kernel) fn is_constant(&self) -> bool {
        self.terms.is_empty()
    }

    /// Candidate key for addresses that differ only in their constant part.
    /// Hash collisions are not equality evidence; callers check occurrences.
    pub(in crate::kernel) fn origin_fingerprint(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.terms.hash(&mut hasher);
        hasher.finish()
    }

    /// Keep addresses with the same symbolic origin adjacent in span indexes.
    pub(in crate::kernel) fn address_order(&self, other: &Self) -> std::cmp::Ordering {
        self.terms
            .cmp(&other.terms)
            .then_with(|| self.constant.cmp(&other.constant))
    }

    pub(in crate::kernel) fn constant_difference(&self, other: &Self) -> Option<i128> {
        (self.terms == other.terms)
            .then(|| self.constant.checked_sub(other.constant))
            .flatten()
    }

    fn add_atom(&mut self, atom: OffsetAtom, coefficient: i128) -> Option<()> {
        if coefficient != 0 {
            let entry = self.terms.entry(atom.clone()).or_insert(0);
            *entry = entry.checked_add(coefficient)?;
            if *entry == 0 {
                self.terms.remove(&atom);
            }
        }
        Some(())
    }

    /// Normalize the explicit offset in one iterative traversal. Building a
    /// fresh form at every Add node would copy a growing prefix quadratically.
    pub(in crate::kernel) fn of<T: crate::kernel::OffsetTree>(offset: &T) -> Option<Self> {
        let mut result = Self::default();
        let mut pending = vec![offset];
        while let Some(offset) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            use crate::kernel::OffsetView;
            match offset.view() {
                OffsetView::Constant(value) => {
                    result.constant = result.constant.checked_add(i128::from(value))?;
                }
                OffsetView::Variable(variable) => {
                    result.add_atom(OffsetAtom::Variable(variable), 1)?;
                }
                OffsetView::Add(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                OffsetView::Int32Scaled {
                    index: value,
                    byte_width,
                } => {
                    let width = i128::from(byte_width);
                    if let Some(value) = value.operand_view().word32_constant() {
                        result.constant = result
                            .constant
                            .checked_add(i128::from(value as i32).checked_mul(width)?)?;
                    } else {
                        result.add_atom(
                            OffsetAtom::Int32(MachineAtom::from_operand(
                                crate::kernel::MachineIntegerType::Int32,
                                value.operand_view(),
                            )),
                            width,
                        )?;
                    }
                }
                OffsetView::Int64Scaled {
                    index: value,
                    byte_width,
                    unsigned,
                } => {
                    let width = i128::from(byte_width);
                    let constant = if unsigned {
                        value.operand_view().uint64_constant().map(i128::from)
                    } else {
                        value.operand_view().int64_constant().map(i128::from)
                    };
                    if let Some(value) = constant {
                        result.constant = result.constant.checked_add(value.checked_mul(width)?)?;
                    } else {
                        result.add_atom(
                            OffsetAtom::Int64 {
                                value: MachineAtom::from_operand(
                                    if unsigned {
                                        crate::kernel::MachineIntegerType::UInt64
                                    } else {
                                        crate::kernel::MachineIntegerType::Int64
                                    },
                                    value.operand_view(),
                                ),
                                unsigned,
                            },
                            width,
                        )?;
                    }
                }
            }
        }
        Some(result)
    }

    pub(in crate::kernel) fn checked_add(&self, other: &Self) -> Option<Self> {
        crate::instrumentation::record_deterministic_work(self.terms.len() + other.terms.len());
        let mut sum = self.clone();
        sum.constant = sum.constant.checked_add(other.constant)?;
        for (atom, coefficient) in &other.terms {
            let entry = sum.terms.entry(atom.clone()).or_insert(0);
            *entry = entry.checked_add(*coefficient)?;
            if *entry == 0 {
                sum.terms.remove(atom);
            }
        }
        Some(sum)
    }

    pub(in crate::kernel) fn checked_negate(&self) -> Option<Self> {
        crate::instrumentation::record_deterministic_work(self.terms.len());
        let mut negated = Self::constant(self.constant.checked_neg()?);
        for (atom, coefficient) in &self.terms {
            negated
                .terms
                .insert(atom.clone(), coefficient.checked_neg()?);
        }
        Some(negated)
    }

    pub(in crate::kernel) fn checked_sub(&self, other: &Self) -> Option<Self> {
        self.checked_add(&other.checked_negate()?)
    }

    /// Where a range edge lies: its address without the constant part, and
    /// that part in bytes. Sums, constant multiples and conversions between
    /// `int32`, `int64` and `uint64` inside an index are read as exact, so `a[i + 1]`,
    /// `(char *)(a + i) + 4` and `a[(uint64)i + 1]` meet at one key.
    ///
    /// That reading is false where an addition wraps, so the result is a
    /// lookup key only. It never says two addresses are equal.
    pub(in crate::kernel) fn edge_key(pointer: &Address) -> Option<(Address, i128)> {
        Self::edge_key_and_spelling(pointer).map(|(key, _)| key)
    }

    /// [`Self::edge_key`], and whether it spells the symbolic part otherwise
    /// than `pointer` does: `a + (int64)i * 20` is keyed as `a[i]`.
    pub(in crate::kernel) fn edge_key_and_spelling(
        pointer: &Address,
    ) -> Option<((Address, i128), bool)> {
        use crate::kernel::{MachineBinaryOp, MachineOperandView};
        let written = Self::of(&pointer.offset)?;
        let mut key = Self::constant(written.constant);
        let mut pending = Vec::new();
        for (atom, coefficient) in written.terms.clone() {
            match atom {
                OffsetAtom::Variable(_) => key.add_atom(atom, coefficient)?,
                OffsetAtom::Int32(value) => {
                    pending.push((value.0, MachineIntegerType::Int32, coefficient));
                }
                OffsetAtom::Int64 { value, .. } => {
                    pending.push((value.0, MachineIntegerType::UInt64, coefficient));
                }
            }
        }
        // An operation reached twice stays one atom the second time, so the
        // walk is linear in the index's distinct nodes.
        let mut opened = std::collections::BTreeSet::new();
        while let Some((value, ty, coefficient)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let view = value.operand_view();
            let constant = |view: MachineOperandView<'_>| {
                view.word32_constant()
                    .map(|bits| i128::from(bits as i32))
                    .or_else(|| view.uint64_constant().map(|bits| i128::from(bits as i64)))
                    .or_else(|| view.int64_constant().map(i128::from))
            };
            if let Some(value) = constant(view) {
                key.constant = key.constant.checked_add(coefficient.checked_mul(value)?)?;
                continue;
            }
            let first = opened.insert(value.id());
            if first
                && let Some((
                    _,
                    ty @ (MachineIntegerType::Int32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64),
                    _,
                    operand,
                )) = view.cast()
            {
                pending.push((operand.retain(ty), ty, coefficient));
                continue;
            }
            let parts =
                first
                    .then(|| view.binary())
                    .flatten()
                    .and_then(|(_, operation, [left, right])| match operation {
                        MachineBinaryOp::Add => Some([Some((left, 1)), Some((right, 1))]),
                        MachineBinaryOp::Subtract => Some([Some((left, 1)), Some((right, -1))]),
                        MachineBinaryOp::Multiply => constant(right)
                            .map(|scale| [Some((left, scale)), None])
                            .or_else(|| constant(left).map(|scale| [Some((right, scale)), None])),
                        _ => None,
                    });
            let Some(parts) = parts else {
                let value = MachineAtom::from_numeric_operand(ty, view);
                let atom = if ty == MachineIntegerType::Int32 {
                    OffsetAtom::Int32(value)
                } else {
                    OffsetAtom::Int64 {
                        value,
                        unsigned: true,
                    }
                };
                key.add_atom(atom, coefficient)?;
                continue;
            };
            for (part, scale) in parts.into_iter().flatten() {
                pending.push((part.retain(ty), ty, coefficient.checked_mul(scale)?));
            }
        }
        let distance = std::mem::take(&mut key.constant);
        let respelled = key.terms != written.terms;
        let root = pointer.with_offset(key.to_offset_term()?);
        Some(((root, distance), respelled))
    }

    /// The offset term this form denotes, or `None` when an atom's
    /// coefficient has no offset spelling (a variable scaled by anything but
    /// one) or a value leaves `i64`.
    pub(in crate::kernel) fn to_offset_term(&self) -> Option<AddressOffset> {
        let mut term = AddressOffset::constant(i64::try_from(self.constant).ok()?);
        // Compact IDs depend on interning order. Legacy spelling output must
        // retain structural order so proof routes do not depend on that order.
        let mut terms: Vec<_> = self.terms.iter().collect();
        terms.sort_by(|(left, _), (right, _)| left.spelling_cmp(right));
        for (atom, coefficient) in terms {
            let coefficient = i64::try_from(*coefficient).ok()?;
            let addend = match atom {
                OffsetAtom::Variable(variable) if coefficient == 1 => {
                    AddressOffset::variable(*variable)
                }
                OffsetAtom::Variable(_) => return None,
                OffsetAtom::Int32(value) => AddressOffset::int32_scaled(
                    value.index_at(MachineIntegerType::Int32)?,
                    coefficient,
                ),
                OffsetAtom::Int64 { value, unsigned } => AddressOffset::int64_scaled(
                    value.index_at(MachineIntegerType::Int64)?,
                    coefficient,
                    *unsigned,
                ),
            };
            term = AddressOffset::add(term, addend);
        }
        Some(term)
    }
}

/// A pointer in class-relative form: the representative block, and the
/// address's offset from that representative's base.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in crate::kernel) struct CanonicalPointer {
    pub(in crate::kernel) representative: AddressBase,
    pub(in crate::kernel) offset: AffineOffset,
}

/// An Integer operand of the pointer walk: a native term, or a shared root
/// read without its native reading where the root allows.
#[derive(Clone, Copy)]
pub(in crate::kernel) enum IntegerOperand<'a> {
    Native(&'a crate::kernel::IntegerTerm),
    Root(&'a crate::kernel::KernelTerm),
}

pub(in crate::kernel) use crate::kernel::primitives::AlgebraicOperand;

/// Whether an asserted algebraic operand is well formed. A lowered root is
/// formed by construction, so only a written term is checked.
pub(in crate::kernel) fn algebraic_operand_well_formed(operand: AlgebraicOperand<'_>) -> bool {
    match operand {
        AlgebraicOperand::Written(term) => term.is_well_formed(),
        AlgebraicOperand::Root(_) => true,
    }
}

impl<'a> From<&'a crate::kernel::IntegerTerm> for IntegerOperand<'a> {
    fn from(term: &'a crate::kernel::IntegerTerm) -> Self {
        Self::Native(term)
    }
}

impl<'a> From<&'a crate::kernel::SharedIntegerTerm> for IntegerOperand<'a> {
    fn from(term: &'a crate::kernel::SharedIntegerTerm) -> Self {
        Self::Root(term.root())
    }
}

/// Closed, persistent pointer, offset, and int32 equality state. Query registration
/// adds only terms and definitional load applications; hypotheses enter through
/// `add_equality`, `add_offset_equality`, and `add_int32_equality`.
/// Cloning copies equality roots into a new lock; hypotheses and unions are
/// never shared mutably. Only unconditional term definitions share the session
/// interner. The locks preserve `PureFactContext`'s Send/Sync contract.
pub(in crate::kernel) struct EqualityGraph {
    pub(in crate::kernel) admitted: admitted::AdmittedInputs,
    state: std::sync::Mutex<EqualityGraphState>,
    // Definitional term annotations, supplied by typed logical-load producers
    // or retained from certified reads after checked expression evaluation.
    // They contain no hypotheses, read authority, or state transport. Like term interning, discovery is shared by evaluation
    // forks; each fork still closes these definitions against its own facts.
    logical_reads: std::sync::Arc<std::sync::Mutex<LogicalPointerReads>>,
    resolve_stored_values: bool,
}

#[derive(Clone, Default)]
struct LogicalPointerReads {
    definitions: crate::persistent::PersistentMap<Address, (Address, Address)>,
    generation: u64,
}

static NEXT_LOGICAL_READ_GENERATION: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(1);

/// Shared clock for checked read equations and structural read definitions.
/// A later definition can invalidate a previously memoized equality miss.
pub(in crate::kernel) fn next_read_definition_generation() -> u64 {
    NEXT_LOGICAL_READ_GENERATION.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

#[cfg(test)]
thread_local! {
    pub(in crate::kernel) static ADDRESS_CLASS_REGISTRATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

thread_local! {
    // Session-local term definitions, like the kernel's load-variable
    // interner. Context reconstruction may not forget how a logical term was
    // constructed. Hypotheses and class unions remain entirely path-local.
    static LOGICAL_POINTER_READS: std::cell::RefCell<
        std::sync::Arc<std::sync::Mutex<LogicalPointerReads>>
    > = std::cell::RefCell::new(std::sync::Arc::new(std::sync::Mutex::new(LogicalPointerReads::default())));
}

/// The logical pointer reads discovered so far, as a value a reusable
/// session captures and restores.
#[derive(Clone)]
pub(in crate::kernel) struct LogicalPointerReadsState(LogicalPointerReads);

pub(in crate::kernel) fn capture_logical_pointer_reads() -> LogicalPointerReadsState {
    LOGICAL_POINTER_READS.with(|reads| {
        LogicalPointerReadsState(
            reads
                .borrow()
                .lock()
                .expect("logical pointer reads are never poisoned")
                .clone(),
        )
    })
}

/// Installs the captured reads as this thread's own table. A fresh table is
/// installed rather than the shared one overwritten, so an evaluation that
/// still holds the previous table keeps what it discovered.
pub(in crate::kernel) fn restore_logical_pointer_reads(state: &LogicalPointerReadsState) {
    LOGICAL_POINTER_READS.with(|reads| {
        *reads.borrow_mut() = std::sync::Arc::new(std::sync::Mutex::new(state.0.clone()));
    });
}

/// Restores the captured reads into the table every live graph shares, so
/// definitions a fact-free shadow evaluation added are gone for all of them
/// (`kernel::fact_stability`).
pub(in crate::kernel) fn restore_logical_pointer_reads_in_place(state: &LogicalPointerReadsState) {
    LOGICAL_POINTER_READS.with(|reads| {
        *reads
            .borrow()
            .lock()
            .expect("logical pointer reads are never poisoned") = state.0.clone();
    });
}

pub(in crate::kernel) fn clear_logical_pointer_reads() {
    LOGICAL_POINTER_READS.with(|reads| *reads.borrow_mut() = Default::default());
}

/// The defining load of a producer-retained typed pointer value. The
/// definition is term metadata, not a hypothesis about the loaded address.
pub fn logical_pointer_read_cell(value: &Address) -> Option<crate::kernel::KernelMemoryRead> {
    if let Some(read) = value.as_loaded_value() {
        return matches!(read.displacement.view(), OffsetView::Constant(0))
            .then(|| crate::kernel::KernelMemoryRead::at(read.point, &read.defining_address));
    }
    let application = LOGICAL_POINTER_READS.with(|reads| {
        reads
            .borrow()
            .lock()
            .expect("logical pointer reads")
            .definitions
            .get(value)
            .map(|(application, _)| application.clone())
    });
    let load = application?.as_loaded_value()?;
    Some(crate::kernel::KernelMemoryRead::at(
        load.point,
        &load.defining_address,
    ))
}

/// `base` without its constant displacement, and that displacement in bytes.
/// Any that would overflow stays in the address.
fn undisplaced(base: &Address) -> (Address, i128) {
    let mut root = base.clone();
    let mut displacement = 0_i128;
    loop {
        let (prefix, bytes) = match root.offset.view() {
            OffsetView::Add(left, right) => match (left.as_const(), right.as_const()) {
                (_, Some(bytes)) => (left.clone(), bytes),
                (Some(bytes), None) => (right.clone(), bytes),
                (None, None) => break,
            },
            OffsetView::Constant(bytes) if bytes != 0 => (AddressOffset::constant(0), bytes),
            _ => break,
        };
        let Some(total) = displacement.checked_add(i128::from(bytes)) else {
            break;
        };
        root.set_offset(prefix);
        displacement = total;
    }
    (root, displacement)
}

/// The most sums [`undisplaced_in`] follows.
const DISPLACED_STEPS: usize = 4;

/// [`undisplaced`], through the sums the addresses left over are registered as
/// equal to: with `e == a + 1` and `a == q + 2`, `e + 2` is five elements into
/// `q`. One lookup for each of at most [`DISPLACED_STEPS`] steps. Pointers
/// stated from each other, as `e == a + 1` beside `a == e - 1`, lead back to
/// the start, and then all of them stand on the same one.
pub(in crate::kernel) fn undisplaced_in(graph: &EqualityGraph, base: &Address) -> (Address, i128) {
    undisplaced_through(graph, base, undisplaced)
}

/// [`undisplaced_in`], where an index the facts give a value is a constant
/// too: with `x == p + j` and `j == 1`, `x + k` is one element after `p` when
/// `k == 0`. One more lookup for each index written in a sum followed.
pub(in crate::kernel) fn undisplaced_by_known_indices(
    graph: &EqualityGraph,
    base: &Address,
) -> (Address, i128) {
    undisplaced_through(graph, base, |place| {
        undisplaced(&place.with_offset(graph.known_indices_in(&place.offset)))
    })
}

fn undisplaced_through(
    graph: &EqualityGraph,
    base: &Address,
    undisplaced: impl Fn(&Address) -> (Address, i128),
) -> (Address, i128) {
    let mut place = undisplaced(base);
    if !graph
        .state
        .lock()
        .expect("equality graph")
        .terms
        .retains_sums()
    {
        return place;
    }
    let mut term = graph.register_address(&place.0);
    let mut passed = Vec::new();
    for _ in 0..DISPLACED_STEPS {
        let Some(sum) = graph.additive_address_for_term(&place.0, term) else {
            break;
        };
        let (root, bytes) = undisplaced(&sum);
        let Some(displacement) = place.1.checked_add(bytes) else {
            break;
        };
        let class = graph.address_class(term);
        let next_term = graph.register_address(&root);
        let next = graph.address_class(next_term);
        if next == class {
            // Another spelling of the same address.
            return (root, displacement);
        }
        passed.push((class, place));
        place = (root, displacement);
        term = next_term;
        if let Some(start) = passed.iter().position(|(class, _)| *class == next) {
            let around = passed.drain(start..);
            let (_, first) = around
                .min_by_key(|(class, _)| *class)
                .expect("the start of the way around");
            return first;
        }
    }
    place
}

/// `offset` as a sum's symbolic part and its constant part, `0` for an offset
/// that adds none.
fn constant_part(offset: &AddressOffset) -> (AddressOffset, i64) {
    if let OffsetView::Add(left, right) = offset.view() {
        for (part, constant) in [(left, right), (right, left)] {
            if let Some(constant) = constant.as_const() {
                return (part.clone(), constant);
            }
        }
    }
    (offset.clone(), 0)
}

/// How many places are asked for a freed block: a pointer's own, then each one
/// that replacing terms by equal sums gives.
const FREED_PLACES: usize = 4;

impl EqualityGraph {
    /// Naming consumes producer definitions, but cannot ask for stored-value
    /// equations: establishing those equations itself calls the naming walk.
    /// Checking graphs add them after naming has established their authority.
    pub(in crate::kernel) fn for_naming() -> Self {
        Self {
            resolve_stored_values: false,
            ..Self::default()
        }
    }
}

/// A resource producer may register terms while this caller is alive.
/// Forks get separate graph locks. Taking mutable access to admit new
/// premises also detaches prior registrations through Arc::make_mut.
#[derive(Default, Debug)]
pub(in crate::kernel) struct CallerGraph(std::sync::Arc<EqualityGraph>);

impl From<EqualityGraph> for CallerGraph {
    fn from(graph: EqualityGraph) -> Self {
        Self(std::sync::Arc::new(graph))
    }
}

impl Clone for CallerGraph {
    fn clone(&self) -> Self {
        Self::from((**self).clone())
    }
}

impl std::ops::Deref for CallerGraph {
    type Target = EqualityGraph;
    fn deref(&self) -> &EqualityGraph {
        &self.0
    }
}

impl std::ops::DerefMut for CallerGraph {
    fn deref_mut(&mut self) -> &mut EqualityGraph {
        std::sync::Arc::make_mut(&mut self.0)
    }
}

impl CallerGraph {
    pub(in crate::kernel) fn registration_target(&self) -> std::sync::Weak<EqualityGraph> {
        std::sync::Arc::downgrade(&self.0)
    }
}

impl Default for EqualityGraph {
    fn default() -> Self {
        Self {
            state: Default::default(),
            admitted: Default::default(),
            logical_reads: LOGICAL_POINTER_READS.with(|reads| reads.borrow().clone()),
            resolve_stored_values: true,
        }
    }
}

impl Clone for EqualityGraph {
    fn clone(&self) -> Self {
        Self {
            logical_reads: self.logical_reads.clone(),
            resolve_stored_values: self.resolve_stored_values,
            admitted: self.admitted.clone(),
            state: std::sync::Mutex::new(self.state.lock().expect("equality graph").clone()),
        }
    }
}

impl std::fmt::Debug for EqualityGraph {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let state = self.state.lock().expect("equality graph");
        f.debug_struct("EqualityGraph")
            .field("members", &state.parent.len())
            .field("loads", &state.loads.len())
            .finish()
    }
}

/// A signature compares only state identities, block identities and an
/// interned affine-offset ID. It never compares states or load trees.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct LoadSignature {
    memory: (u32, u32),
    address_block: AddressBase,
    address_offset: u64,
    kind: crate::kernel::LoadKind,
}

#[derive(Clone)]
struct LoadApplication {
    memory: (u32, u32),
    address_block: AddressBase,
    address_offset: AffineOffset,
    /// Two reads of one address are one value only when they are one kind.
    kind: crate::kernel::LoadKind,
}

/// Hash-consing the affine sequence uses shallow keys. Offset atoms hold
/// interned machine terms, so a map comparison never descends into a term.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum OffsetPart {
    Constant(i128),
    Term(u64, OffsetAtom, i128),
}

/// Positions in the two append-only merge journals. Only a graph-owned
/// consumer may keep one. A query-local graph inherits both positions.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(in crate::kernel) struct ClassCursor {
    terms: usize,
    pointers: usize,
}

impl EqualityGraphState {
    fn class_cursor(&self) -> ClassCursor {
        ClassCursor {
            terms: self.terms.merge_depth(),
            pointers: self.merge_history.as_ref().map_or(0, |node| node.depth),
        }
    }
}

impl EqualityGraph {
    pub(in crate::kernel) fn with_memory_frames<R>(
        &self,
        access: impl FnOnce(&mut crate::kernel::primitives::MemoryFrames) -> R,
    ) -> R {
        access(&mut self.state.lock().expect("equality graph").memory_frames)
    }

    pub(in crate::kernel) fn class_cursor(&self) -> ClassCursor {
        self.state.lock().expect("equality graph").class_cursor()
    }

    /// Only the context that owns both this graph and the separation
    /// index advances the latter's typed address cursor.
    pub(in crate::kernel) fn take_address_merges(
        &self,
        cursor: &mut Option<ClassCursor>,
    ) -> Vec<terms::TermClassMerge> {
        let state = self.state.lock().expect("equality graph");
        cursor
            .replace(state.class_cursor())
            .map(|old| state.terms.merges_after(old.terms))
            .unwrap_or_default()
    }

    pub(in crate::kernel) fn class_delta(
        &self,
        cursor: ClassCursor,
    ) -> (Vec<terms::TermClassMerge>, Vec<PointerClassMerge>) {
        let state = self.state.lock().expect("equality graph");
        let mut pointers = Vec::new();
        let mut next = state.merge_history.as_deref();
        while let Some(node) = next.filter(|node| node.depth > cursor.pointers) {
            crate::instrumentation::record_deterministic_work(1);
            pointers.push(node.merge.clone());
            next = node.parent.as_deref();
        }
        pointers.reverse();
        (state.terms.merges_after(cursor.terms), pointers)
    }
}

#[derive(Clone, Default)]
struct EqualityGraphState {
    /// The registration and class payloads fork under the same lock.
    memory_frames: crate::kernel::primitives::MemoryFrames,
    registered_shared_pointer_operands: crate::persistent::PersistentSet<u64>,
    has_separation_sources: bool,
    /// The ordering of admitted source handles forks with the graph.
    pointer_fact_inputs: terms::PointerFactSources,
    condition_pointer_fact_inputs: terms::PointerFactSources,
    /// Pointer definitions alone must not activate scalar constant discovery.
    has_scalar_inputs: bool,
    /// Non-equality integer comparisons admitted while no equality inputs are
    /// present, deferred so sibling branches with deep shared expressions do
    /// not walk their operand DAGs unless an equality or condition query needs
    /// congruence over them.
    pending_integer_comparisons: Option<std::sync::Arc<PendingIntegerComparison>>,
    terms: terms::TermClasses,
    input_history: Option<std::sync::Arc<inputs::History>>,
    checked_read_inputs: crate::persistent::PersistentSet<(Address, Address)>,
    checked_pointer_inputs: crate::persistent::PersistentSet<(Pointer, Pointer)>,
    checked_pointer_read_inputs: crate::persistent::PersistentSet<(Address, Address)>,
    logical_values: crate::persistent::PersistentSet<Address>,
    /// Compound query dependencies already registered at this metadata
    /// generation. Later producer definitions invalidate a miss lazily.
    logical_query_dependencies: crate::persistent::PersistentMap<Address, u64>,
    /// Typed reads and pointer-valued calls whose argument dependencies
    /// have been filed. Their uses follow this graph's subsequent merges.
    registered_applications: crate::persistent::PersistentSet<AddressBase>,
    checked_read_generation: u64,
    /// The exact class-merge delta stream. A consumer with a persistent
    /// class-keyed index can update only entries in the moved class. Clones
    /// share the prefix. A scope with independent premises has its own origin.
    merge_origin: std::sync::Arc<()>,
    merge_history: Option<std::sync::Arc<PointerMergeHistory>>,
    parent: crate::persistent::PersistentMap<AddressBase, (AddressBase, AffineOffset)>,
    members: crate::persistent::PersistentMap<
        AddressBase,
        crate::persistent::PersistentMap<AddressBase, AffineOffset>,
    >,
    // Weight includes application uses, so repeatedly joining a fresh block
    // to one with many parents never reindexes the large side.
    weights: crate::persistent::PersistentMap<AddressBase, usize>,
    // A storage coordinate is retained evidence, not the union-find root.
    // None records an ambiguous class. Append-only merges cannot regain a
    // unique anchor; no member enumeration is needed to answer a query.
    storage_anchors: crate::persistent::PersistentMap<AddressBase, Option<AddressBase>>,
    /// The freed allocations filed in `freed_anchors` and in the address
    /// classes, as the last memory that asked recorded them.
    filed_freed: crate::kernel::primitives::HashedOrdMap<Address, Option<AllocationSize>>,
    /// The same for blocks passed to a `realloc` whose outcome is undecided.
    filed_reallocating: crate::kernel::primitives::HashedOrdMap<Address, Option<AllocationSize>>,
    /// One freed allocation base per affine class, after the name of its start
    /// that is in the class, but for the class of the caller's pointers. Those
    /// share one block however far apart they are, so a block freed among them
    /// is filed at its place instead.
    freed_anchors: crate::persistent::PersistentMap<AddressBase, (Address, Address)>,
    /// Freed bases, each after its name, that an equality has put among the
    /// caller's pointers since the last query, which files their places.
    freed_outside: Vec<(Address, Address)>,
    /// For a class, a pointer that a fact puts it at some displacement from
    /// without naming the displacement, as `exists k { result == a + k }` does.
    open_anchors: crate::persistent::PersistentMap<AddressBase, Address>,
    loads: crate::persistent::PersistentMap<AddressBase, LoadApplication>,
    uses: crate::persistent::PersistentMap<
        AddressBase,
        crate::persistent::PersistentSet<AddressBase>,
    >,
    signatures: crate::persistent::PersistentMap<LoadSignature, AddressBase>,
    load_signatures: crate::persistent::PersistentMap<AddressBase, LoadSignature>,
    offset_parts: crate::persistent::PersistentMap<OffsetPart, u64>,
}

/// `base(moved) = base(kept) + moved_from_kept` at one trusted class merge.
/// The graph has already checked and closed the equality before recording
/// this delta; the record is an index update, not independent evidence.
#[derive(Clone, Debug)]
pub(in crate::kernel) struct PointerClassMerge {
    pub(in crate::kernel) moved: AddressBase,
    pub(in crate::kernel) kept: AddressBase,
    pub(in crate::kernel) moved_from_kept: AffineOffset,
}

/// A registered address term, local to this graph and its descendants.
/// Two terms can belong to the same class. Only compare their current
/// classes, after registering all the inputs to the operation.
#[derive(Clone, Copy)]
pub(in crate::kernel) struct RegisteredAddress(u64);

/// Registration of other entries can change the roots before filing.
pub(in crate::kernel) struct RangeClasses {
    pub(in crate::kernel) base: RegisteredAddress,
    pub(in crate::kernel) start: RegisteredAddress,
    pub(in crate::kernel) footprint: Option<u64>,
}

#[derive(Clone)]
struct PendingIntegerComparison {
    op: Op,
    operands: [crate::kernel::SharedIntegerTerm; 2],
    value: bool,
    parent: Option<std::sync::Arc<PendingIntegerComparison>>,
}

#[derive(Clone)]
struct PointerMergeHistory {
    depth: usize,
    merge: PointerClassMerge,
    parent: Option<std::sync::Arc<PointerMergeHistory>>,
}

/// Frees the nodes of a parent list that only it holds, one at a time. A
/// derived drop would recurse once per node, past the stack on a long list.
fn release_parents<T>(
    mut parent: Option<std::sync::Arc<T>>,
    take_parent: impl Fn(&mut T) -> Option<std::sync::Arc<T>>,
) {
    while let Some(mut node) = parent.and_then(std::sync::Arc::into_inner) {
        parent = take_parent(&mut node);
    }
}

impl Drop for PendingIntegerComparison {
    fn drop(&mut self) {
        release_parents(self.parent.take(), |node| node.parent.take());
    }
}

impl Drop for PointerMergeHistory {
    fn drop(&mut self) {
        release_parents(self.parent.take(), |node| node.parent.take());
    }
}

impl EqualityGraph {
    /// Register the exact symbolic pointer value just constructed by a typed
    /// load. This is trusted-kernel term metadata, not an assumed
    /// equality: the producer supplies the canonical defining state and
    /// address. Never recover this equation by decoding pointer arithmetic.
    #[cfg(test)]
    pub(in crate::kernel) fn register_pointer_read_definition(
        &self,
        value: &Address,
        memory: &crate::kernel::SharedMemory,
        address: &Address,
    ) {
        self.register_pointer_read_definition_at(
            value,
            &crate::kernel::ProgramPoint::at(memory),
            address,
        );
    }

    /// [`Self::register_pointer_read_definition`] of a read made at `site`,
    /// when the producer has one: the application records it as its read
    /// site and is the same term.
    pub(in crate::kernel) fn register_pointer_read_definition_at(
        &self,
        value: &Address,
        site: &crate::kernel::ProgramPoint,
        address: &Address,
    ) {
        // A loaded-pointer identity is its own definition.
        if value.as_loaded_value().is_some() {
            return;
        }
        let application = Address::loaded_value_at(site, address);
        let mut reads = self.logical_reads.lock().expect("logical pointer reads");
        if let Some(existing) = reads.definitions.get(value) {
            assert_eq!(
                &existing.0, &application,
                "conflicting logical pointer definition"
            );
            return;
        }
        reads.definitions = reads
            .definitions
            .with_inserted(value.clone(), (application, address.clone()));
        reads.generation =
            NEXT_LOGICAL_READ_GENERATION.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }

    /// Whether this graph reads the thread's current logical-read table: a
    /// session restore or clear installs a fresh table, which a graph built
    /// before it does not see.
    pub(in crate::kernel) fn reads_current_logical_reads(&self) -> bool {
        LOGICAL_POINTER_READS
            .with(|reads| std::sync::Arc::ptr_eq(&reads.borrow(), &self.logical_reads))
    }

    pub(in crate::kernel) fn shares_read_configuration_with(&self, other: &Self) -> bool {
        self.resolve_stored_values == other.resolve_stored_values
            && std::sync::Arc::ptr_eq(&self.logical_reads, &other.logical_reads)
    }

    /// Whether an operation on this graph is under way, so that starting
    /// another from inside it would wait on itself.
    pub(in crate::kernel) fn is_in_use(&self) -> bool {
        matches!(
            self.state.try_lock(),
            Err(std::sync::TryLockError::WouldBlock)
        )
    }

    pub(in crate::kernel) fn logical_read_generation(&self) -> u64 {
        let definitions = self
            .logical_reads
            .lock()
            .expect("logical pointer reads")
            .generation;
        let checked = self
            .state
            .lock()
            .expect("equality graph")
            .checked_read_generation;
        definitions
            .max(checked)
            .max(crate::kernel::prelude::load_definition_generation())
    }

    /// Admit an equality checked by a read producer into this branch's graph.
    /// Register definitions before closing it, so all consumers see the same
    /// congruence consequences. Memos made before a new union are invalidated.
    pub(in crate::kernel) fn add_checked_read_equality(&self, left: &Address, right: &Address) {
        let mut state = self.state.lock().expect("equality graph");
        let pair = (left.clone(), right.clone());
        if state.checked_read_inputs.contains(&pair) {
            return;
        }
        state.checked_read_inputs = state.checked_read_inputs.with_value(pair);
        self.flush_pending_integer_comparisons(&mut state);
        self.register_logical_read_values(&mut state, [left, right]);
        state.register_blocks([left.base.clone(), right.base.clone()]);
        let left_address = state.register_pointer_address(left);
        let right_address = state.register_pointer_address(right);
        let address_changed = state
            .terms
            .add_address_equality(left_address, right_address);
        // Keep the selected producer terms even when definitions already
        // imply the union. Read diagnostics name this producer.
        state.remember_input(inputs::Input::CheckedRead(left.clone(), right.clone()));
        if state.close(vec![(left.clone(), right.clone())]) || address_changed {
            state.checked_read_generation =
                NEXT_LOGICAL_READ_GENERATION.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }

    /// Retain the complete value supplied by the selected typed read producer.
    /// The equality and its memo invalidation stay local to this branch.
    pub(in crate::kernel) fn add_checked_pointer_equality(&self, left: &Pointer, right: &Pointer) {
        {
            let mut state = self.state.lock().expect("equality graph");
            let pair = (left.clone(), right.clone());
            if state.checked_pointer_inputs.contains(&pair) {
                return;
            }
            state.checked_pointer_inputs = state.checked_pointer_inputs.with_value(pair);
        }
        self.add_checked_read_equality(left.address(), right.address());
        let mut state = self.state.lock().expect("equality graph");
        state.remember_input(inputs::Input::Other);
        if state.terms.add_pointer_equality(left, right) {
            state.checked_read_generation =
                NEXT_LOGICAL_READ_GENERATION.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        state.close(Vec::new());
    }

    /// Whole pointer reads linked by the selected memory producer share
    /// their origin and opaque bounds, independently of the eventual type.
    pub(in crate::kernel) fn add_checked_pointer_read_equality(
        &self,
        left: &Address,
        right: &Address,
    ) {
        {
            let mut state = self.state.lock().expect("equality graph");
            let pair = (left.clone(), right.clone());
            if state.checked_pointer_read_inputs.contains(&pair) {
                return;
            }
            state.checked_pointer_read_inputs = state.checked_pointer_read_inputs.with_value(pair);
        }
        self.add_checked_read_equality(left, right);
        let mut state = self.state.lock().expect("equality graph");
        state.remember_input(inputs::Input::Other);
        if state.terms.merge_pointer_read_domains(left, right) {
            state.checked_read_generation =
                NEXT_LOGICAL_READ_GENERATION.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        state.close(Vec::new());
    }

    /// Cached domain knowledge only: no congruence closure, registration or
    /// memory-read recovery is performed on the query path.
    pub(in crate::kernel) fn opaque_pointer_domain(
        &self,
        origin: &Address,
    ) -> crate::kernel::assumptions::PointerDomain {
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .opaque_pointer_domain(origin)
    }

    #[cfg(test)]
    pub(in crate::kernel) fn bounds_owner_is_root(&self, origin: &Address) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, [origin]);
        state.terms.bounds_owner_is_root(origin)
    }

    pub(in crate::kernel) fn bounds_owners_equal(&self, left: &Address, right: &Address) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, [left, right]);
        state.terms.bounds_owners_equal(left, right)
    }

    fn register_logical_read_values<'a>(
        &self,
        state: &mut EqualityGraphState,
        values: impl IntoIterator<Item = &'a Address>,
    ) {
        let mut reads = self.logical_reads.lock().expect("logical pointer reads");
        let mut pending: Vec<_> = values.into_iter().cloned().collect();
        let mut definitions = Vec::new();
        let mut stored_values = Vec::new();
        let mut stored_slices = Vec::new();
        while let Some(value) = pending.pop() {
            let direct_read = value.as_loaded_value();
            if state.logical_values.contains(&value) {
                continue;
            }
            // A pointer read equals the pointer its state stores at the
            // read's address (the read-over-write authority): memory records
            // it, so it is term metadata like a definition, never a fact.
            if self.resolve_stored_values
                && let AddressBase::Load(_) = &value.base
            {
                let read = value.with_offset(AddressOffset::constant(0));
                if !state.logical_values.contains(&read) {
                    state.logical_values = state.logical_values.with_value(read.clone());
                    // The authority uses the producer-only naming context,
                    // which reads this thread's read table itself.
                    drop(reads);
                    let stored = crate::kernel::eval::pointer_read_over_write_program_value(&read);
                    reads = self.logical_reads.lock().expect("logical pointer reads");
                    if let Some(stored) = stored {
                        pending.push(stored.address().clone());
                        definitions.push((read.clone(), stored.address().clone()));
                        stored_values.push((read, stored));
                    }
                }
            }
            // A slice read equals the slice its state stores in the whole
            // cell, data pointer and count (`design/rust-slice-values.md`,
            // step 2b-ii-b): the same producer metadata, one indexed lookup.
            if self.resolve_stored_values
                && let AddressBase::SliceData(load) = &value.base
            {
                let read = value.with_offset(AddressOffset::constant(0));
                if !state.logical_values.contains(&read) {
                    state.logical_values = state.logical_values.with_value(read.clone());
                    drop(reads);
                    let stored = crate::kernel::eval::stored_slice_of_load(load);
                    reads = self.logical_reads.lock().expect("logical pointer reads");
                    if let Some(stored) = stored {
                        let slice = Pointer::slice_read(
                            load.point().clone(),
                            load.cell(),
                            stored.program_type(),
                        );
                        pending.push(stored.address().clone());
                        definitions.push((read, stored.address().clone()));
                        stored_slices.push((slice, stored));
                    }
                }
            }
            if let Some(load) = direct_read {
                state.logical_values = state.logical_values.with_value(value.clone());
                pending.push(load.defining_address);
                crate::instrumentation::record_deterministic_work(1);
            }
            if reads.definitions.is_empty() {
                continue;
            }
            let Some((application, address)) = reads.definitions.get(&value) else {
                if matches!(value.offset.view(), OffsetView::Add(..)) {
                    if state.logical_query_dependencies.get(&value) == Some(&reads.generation) {
                        continue;
                    }
                    state
                        .logical_query_dependencies
                        .insert(value.clone(), reads.generation);
                }
                // Register only producer-retained dependencies of the selected
                // expression. The lookup identifies an original definition;
                // it does not assert that arbitrary scaled arithmetic is a
                // pointer load, nor manufacture a shifted equality premise.
                if matches!(value.base, AddressBase::Symbolic(_))
                    && !matches!(value.offset.view(), OffsetView::Constant(0))
                {
                    let base = value.with_offset(AddressOffset::constant(0));
                    if reads.definitions.contains_key(&base) {
                        pending.push(base);
                    }
                }
                continue;
            };
            state.logical_values = state.logical_values.with_value(value.clone());
            // A nested load may use a previously constructed logical pointer
            // as its source address. Register only that explicit dependency.
            pending.push(address.clone());
            if value != *application {
                definitions.push((value, application.clone()));
            }
            crate::instrumentation::record_deterministic_work(1);
        }
        drop(reads);
        for (value, application) in &definitions {
            state.register_blocks([value.base.clone(), application.base.clone()]);
        }
        for (value, application) in &definitions {
            let value = state.register_pointer_address(value);
            let application = state.register_pointer_address(application);
            state.terms.add_address_equality(value, application);
        }
        // A complete stored pointer supplies the read's object and bounds,
        // not merely its numeric address. Keep this producer definition in
        // the graph so lowering can retain the read's structural identity.
        for (read, stored) in stored_values {
            let read = Pointer::new(read, stored.program_type());
            state.remember_input(inputs::Input::Other);
            state.terms.add_pointer_equality(&read, &stored);
        }
        for (read, stored) in stored_slices {
            state.remember_input(inputs::Input::Other);
            state.terms.add_pointer_equality(&read, &stored);
        }
        for (value, application) in &definitions {
            state.remember_input(inputs::Input::Address(value.clone(), application.clone()));
        }
        state.close(definitions);
    }

    /// Merges added after `ancestor`, oldest first. `None` means the graphs
    /// do not share a persistent merge prefix (for example, after restricting
    /// premises); a class-keyed consumer must not reuse that ancestor index.
    #[cfg(test)]
    pub(in crate::kernel) fn pointer_merges_since(
        &self,
        ancestor: &Self,
    ) -> Option<Vec<PointerClassMerge>> {
        let (origin, mut cursor) = {
            let state = self.state.lock().expect("equality graph");
            (state.merge_origin.clone(), state.merge_history.clone())
        };
        let (previous_origin, previous) = {
            let state = ancestor.state.lock().expect("equality graph");
            (state.merge_origin.clone(), state.merge_history.clone())
        };
        if !std::sync::Arc::ptr_eq(&origin, &previous_origin) {
            return None;
        }
        let previous_depth = previous.as_ref().map_or(0, |node| node.depth);
        let mut merges = Vec::new();
        while !match (&cursor, &previous) {
            (None, None) => true,
            (Some(current), Some(previous)) => std::sync::Arc::ptr_eq(current, previous),
            _ => false,
        } {
            let merge = cursor.as_ref()?;
            // A sibling or newer checkpoint cannot be this prefix. Stop at
            // its depth instead of walking the shared history to the root.
            if merge.depth <= previous_depth {
                return None;
            }
            crate::instrumentation::record_deterministic_work(1);
            merges.push(merge.merge.clone());
            cursor = merge.parent.clone();
        }
        merges.reverse();
        Some(merges)
    }

    /// Retain an explicit alignment premise on its typed address class. Only
    /// power-of-two alignments enter; merging keeps the strongest source in
    /// constant work and never infers alignment from a pointee type.
    pub(in crate::kernel) fn register_alignment(&self, pointer: &Address, alignment: u64) {
        if !alignment.is_power_of_two() {
            return;
        }
        let address = self.register_address(pointer);
        let mut state = self.state.lock().expect("equality graph");
        state.terms.retain_alignment(address.0, alignment, pointer);
    }

    pub(in crate::kernel) fn alignment_witness(&self, pointer: &Address) -> Option<(u64, Address)> {
        let address = self.register_address(pointer);
        let state = self.state.lock().expect("equality graph");
        state.terms.alignment_witness(address.0)
    }

    /// Typed address applications share the graph's offset closure. This is
    /// trusted index registration, not an additional premise or a new pointer
    /// representation. Only registered addresses are propagated by merges.
    pub(in crate::kernel) fn register_address(&self, pointer: &Address) -> RegisteredAddress {
        #[cfg(test)]
        ADDRESS_CLASS_REGISTRATIONS.with(|count| count.set(count.get() + 1));
        let mut state = self.state.lock().expect("equality graph");
        // Class lookup and equality must see the same producer definitions.
        // Register only this term's retained dependencies; never recover them
        // by scanning premises, resources, or other logical reads.
        self.register_logical_read_values(&mut state, [pointer]);
        state.register_blocks([pointer.base.clone()]);
        // Keep one stable raw application for this explicit address. Its
        // checked affine projection joins the same class; later coordinate
        // changes must not strand a resource payload on an older projection.
        RegisteredAddress(state.register_pointer_address(pointer))
    }

    /// Resolve in the current snapshot without registering terms or closing
    /// definitions. In particular, an address handle survives a later merge.
    pub(in crate::kernel) fn address_class(&self, address: RegisteredAddress) -> u64 {
        self.address_class_root(address.0)
    }

    /// The class of the number `pointer` has as an address.
    pub(in crate::kernel) fn numeric_address_class(&self, pointer: &Address) -> u64 {
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, [pointer]);
        state.register_pointer_address(pointer);
        let number = state.terms.numeric_address(pointer);
        state.terms.scalar_class_root(number)
    }

    /// Register one retained order-bound operand. Candidate discovery
    /// does not manufacture a native pointer or any ownership evidence.
    pub(in crate::kernel) fn register_indexed_address(
        &self,
        base: &Address,
        index: crate::kernel::MachineOperandView<'_>,
        successor: bool,
        width: u32,
    ) -> RegisteredAddress {
        use crate::kernel::{KernelTerm, MachineOperandView as V};
        let format = MachineIntegerType::Int32;
        let root = if successor {
            let one = KernelTerm::int32_literal(1);
            KernelTerm::machine_add_folded32(format, [index, V::Shared(&one)])
        } else {
            KernelTerm::retained_machine_operand(format, index)
        };
        let observation =
            crate::kernel::IntegerTerm::Machine(V::Shared(&root).retain(MachineIntegerType::Int32));
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, [], [], [(&observation).into()]);
        self.register_logical_read_values(&mut state, [base]);
        state.register_blocks([base.base.clone()]);
        state.register_pointer_address(base);
        let (representative, delta) = state.find(&base.base);
        RegisteredAddress(state.terms.index_address_query(
            base,
            &root,
            width,
            representative,
            &delta,
        ))
    }

    /// An explicit additive address already registered in this address's
    /// checked class. It selects a base, never bounds or access authority.
    pub(in crate::kernel) fn additive_address(&self, pointer: &Address) -> Option<Address> {
        self.additive_address_for_term(pointer, self.register_address(pointer))
    }

    #[cfg(test)]
    pub(in crate::kernel) fn term_count(&self) -> usize {
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .node_count()
    }

    pub(in crate::kernel) fn additive_address_for_term(
        &self,
        pointer: &Address,
        term: RegisteredAddress,
    ) -> Option<Address> {
        let mut state = self.state.lock().expect("equality graph");
        state.terms.additive_address(term.0).or_else(|| {
            state
                .terms
                .additive_offset(&pointer.offset, false)
                .map(|offset| pointer.with_offset(offset))
        })
    }

    /// The same checked address in a retained wide-index coordinate, when
    /// the supplying range carries wide bounds. This adds no bound or authority.
    fn wide_additive_address(&self, pointer: &Address) -> Option<Address> {
        let id = self.register_address(pointer).0;
        let mut state = self.state.lock().expect("equality graph");
        state
            .terms
            .additive_offset(&pointer.offset, true)
            .map(|offset| pointer.with_offset(offset))
            .or_else(|| state.terms.wide_additive_address(id))
            .or_else(|| {
                // A symbolic cursor can be equal to a narrow external address
                // whose offset class retains the wide producer. Same-block
                // pointer equations enter as offset equations, so that wide
                // spelling need not have its own registered address node.
                // Follow the one retained address and its one retained offset;
                // never enumerate aliases in either equality class.
                let spelling = state.terms.additive_address(id)?;
                let offset = state.terms.additive_offset(&spelling.offset, true)?;
                Some(spelling.with_offset(offset))
            })
    }

    /// A typed pair of byte endpoints used only to select retained resource
    /// occurrences. Congruence follows late endpoint equalities. Equal
    /// footprints do not establish authority, bounds, or initialization.
    pub(in crate::kernel) fn register_footprint(
        &self,
        start: RegisteredAddress,
        end: RegisteredAddress,
    ) -> u64 {
        let mut state = self.state.lock().expect("equality graph");
        let start = state.terms.class_root(start.0);
        let end = state.terms.class_root(end.0);
        state.terms.footprint(start, end)
    }

    pub(in crate::kernel) fn register_range_footprint(
        &self,
        range: &crate::kernel::MemoryRange,
    ) -> u64 {
        let start = self.register_address(&range.start_pointer());
        let end = self.register_address(&range.end_pointer());
        self.register_footprint(start, end)
    }

    /// Register each range endpoint once in this graph. A written zero
    /// starts at the base. A symbolic footprint uses the same start as
    /// the point index, even if registering its end merges classes.
    pub(in crate::kernel) fn register_range(
        &self,
        range: &crate::kernel::MemoryRange,
    ) -> RangeClasses {
        let base = self.register_address(range.base());
        let start = if range.starts_at_base() {
            base
        } else {
            self.register_address(&range.start_pointer())
        };
        let footprint = range.has_symbolic_bounds().then(|| {
            let end = self.register_address(&range.end_pointer());
            self.register_footprint(start, end)
        });
        RangeClasses {
            base,
            start,
            footprint,
        }
    }

    pub(in crate::kernel) fn address_class_root(&self, id: u64) -> u64 {
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .class_root(id)
    }

    /// Read the class coordinate without registering new applications.
    pub(in crate::kernel) fn canonical_pointer(
        &self,
        pointer: &Address,
    ) -> Option<CanonicalPointer> {
        self.state
            .lock()
            .expect("equality graph")
            .canonical(pointer)
    }

    /// Read the storage block already selected by this address's class.
    pub(in crate::kernel) fn indexed_storage_block(
        &self,
        pointer: &Address,
    ) -> Option<AddressBase> {
        let state = self.state.lock().expect("equality graph");
        let coordinate = state.canonical(pointer)?;
        state.storage_anchor(&coordinate.representative)
    }

    /// File in the graph the allocations freed since the last call, and those
    /// passed since to a `realloc` whose outcome is undecided. Class merges
    /// carry the entries from here on.
    pub(in crate::kernel) fn file_freed(
        &self,
        freed: &crate::kernel::primitives::HashedOrdMap<Address, Option<AllocationSize>>,
        reallocating: &crate::kernel::primitives::HashedOrdMap<Address, Option<AllocationSize>>,
    ) {
        let mut state = self.state.lock().expect("equality graph");
        if !state.filed_reallocating.ptr_eq(reallocating) {
            let filed = std::mem::replace(&mut state.filed_reallocating, reallocating.clone());
            self.file_blocks(&mut state, &filed, reallocating);
        }
        if !state.filed_freed.ptr_eq(freed) {
            let filed = std::mem::replace(&mut state.filed_freed, freed.clone());
            self.file_blocks(&mut state, &filed, freed);
        }
    }

    fn file_blocks(
        &self,
        state: &mut EqualityGraphState,
        filed: &crate::kernel::primitives::HashedOrdMap<Address, Option<AllocationSize>>,
        blocks: &crate::kernel::primitives::HashedOrdMap<Address, Option<AllocationSize>>,
    ) {
        for change in filed.diff(blocks) {
            let base = change.key();
            if !blocks.contains_key(base) {
                continue;
            }
            // A pointer copied before the allocation's null check still has
            // the name the result had then.
            let unchecked = base.unchecked_allocation_name();
            for name in std::iter::once(base).chain(&unchecked) {
                self.register_logical_read_values(state, [name]);
                state.register_blocks([name.base.clone()]);
                let id = state.register_pointer_address(name);
                let numeric = state.terms.numeric_address(name);
                for id in [id, numeric] {
                    if !state.keeps_freed(state.terms.freed_address(id), base) {
                        state.terms.retain_freed_address(id, base);
                    }
                }
                state.file_freed_block(name, base);
            }
        }
    }

    /// A few spellings of `pointer`, through the equalities this graph
    /// holds, that may lie in one of the filed allocations. They select what
    /// to ask the memory and prove nothing. A query
    /// is a fixed number of lookups. A class keeps the last freed base it is
    /// given. False beside them if the graph was given more equalities for
    /// `pointer` than it keeps, so the pointer may lie in another block.
    pub(in crate::kernel) fn freed_spellings(&self, pointer: &Address) -> (Vec<Address>, bool) {
        let address = self.register_address(pointer);
        let additive = self.additive_address_for_term(pointer, address);
        let mut state = self.state.lock().expect("equality graph");
        let mut spellings: Vec<_> = state
            .terms
            .freed_address(address.0)
            .cloned()
            .into_iter()
            .collect();
        for (name, base) in std::mem::take(&mut state.freed_outside) {
            state.file_freed_block(&name, &base);
        }
        let coordinate = state.canonical(pointer);
        // A call's result has a base of its own. Its equality to a pointer the
        // caller passed in gives its place among the caller's pointers.
        let translated = coordinate
            .as_ref()
            .and_then(|at| state.outside_place(at))
            .map(|offset| Address::new(AddressBase::ExternalArgument, offset));
        spellings.extend(additive);
        let mut complete = true;
        for start in std::iter::once(pointer.clone()).chain(translated) {
            if start.base == AddressBase::ExternalArgument {
                complete &= state.terms.push_freed_beside(&start.offset, &mut spellings);
            }
            state.push_freed_places(&start, &mut spellings);
            spellings.push(start);
        }
        // A comparison with a displaced pointer, `q == p + 1`, equates two
        // numbers. The class of a number keeps one displaced spelling.
        let displaced = state.terms.numeric_address_spelling(pointer);
        if displaced != *pointer && !displaced.base.proven_distinct(&pointer.base) {
            if displaced.base == AddressBase::ExternalArgument {
                complete &= state
                    .terms
                    .push_freed_beside(&displaced.offset, &mut spellings);
            }
            state.push_freed_places(&displaced, &mut spellings);
        }
        spellings.extend(coordinate.and_then(|coordinate| {
            let (name, base) = state.freed_anchors.get(&coordinate.representative)?;
            let (_, delta) = state.find(&name.base);
            let offset = coordinate.offset.checked_sub(&delta)?.to_offset_term()?;
            Some(base.with_offset(offset))
        }));
        (spellings, complete)
    }

    /// Preserve the supplied address unless its class has one concrete storage
    /// anchor. Re-expression uses the checked affine class relation, never an
    /// arbitrary representative or an alias walk. This does not establish
    /// object provenance, lifetime, bounds, ownership, or writability.
    pub(in crate::kernel) fn storage_address(&self, pointer: &Address) -> Address {
        if EqualityGraphState::is_storage_block(&pointer.base) {
            return pointer.clone();
        }
        let address = self.register_address(pointer);
        let mut state = self.state.lock().expect("equality graph");
        if let Some(mut storage) = state.terms.storage_address(address.0) {
            if let Some(offset) =
                AffineOffset::of(&storage.offset).and_then(|offset| offset.to_offset_term())
            {
                storage.set_offset(offset);
            }
            return storage;
        }
        let base = pointer.object_base();
        if base != *pointer {
            let id = state.register_pointer_address(&base);
            if let Some(storage) = state.terms.storage_address(id)
                && let Some(offset) = AffineOffset::of(&pointer.offset)
                    .and_then(|offset| offset.checked_sub(&AffineOffset::of(&base.offset)?))
                    .and_then(|delta| delta.checked_add(&AffineOffset::of(&storage.offset)?))
                    .and_then(|offset| offset.to_offset_term())
            {
                return storage.with_offset(offset);
            }
        }
        let Some(coordinate) = state.canonical(pointer) else {
            return pointer.clone();
        };
        let Some(block) = state.storage_anchor(&coordinate.representative) else {
            return pointer.clone();
        };
        let (root, delta) = state.find(&block);
        if root != coordinate.representative {
            return pointer.clone();
        }
        coordinate
            .offset
            .checked_sub(&delta)
            .and_then(|offset| offset.to_offset_term())
            .map(|offset| Address::new(block, offset))
            .unwrap_or_else(|| pointer.clone())
    }

    /// File that a fact puts `placed` in the object of `base`, at a
    /// displacement it does not name. The first such object of a class stays.
    pub(in crate::kernel) fn admit_open_place(&self, placed: &AddressBase, base: &Address) {
        let mut state = self.state.lock().expect("equality graph");
        let root = state.find(placed).0;
        let origin = state.find(&base.base).0;
        let base = match state.open_anchors.get(&origin) {
            Some(known) => known.clone(),
            None => base.object_base(),
        };
        if root != state.find(&AddressBase::ExternalArgument).0
            && root != state.find(&base.base).0
            && !state.open_anchors.contains_key(&root)
        {
            state.open_anchors.insert(root, base);
        }
    }

    /// A pointer into the object that a fact puts `pointer` in without naming
    /// the place, as [`Self::admit_open_place`] filed it. One lookup.
    pub(in crate::kernel) fn open_place(&self, pointer: &Address) -> Option<Address> {
        let state = self.state.lock().expect("equality graph");
        state
            .open_anchors
            .get(&state.find(&pointer.base).0)
            .cloned()
    }

    /// Re-express one known address in a selected block's coordinates. This
    /// uses the trusted affine class relation, never enumerates class members.
    pub(in crate::kernel) fn pointer_in_block(
        &self,
        pointer: &Address,
        block: &AddressBase,
    ) -> Option<Address> {
        let state = self.state.lock().expect("equality graph");
        let pointer = state.canonical(pointer)?;
        let (representative, delta) = state.find(block);
        if pointer.representative != representative {
            return None;
        }
        Some(Address::new(
            block.clone(),
            pointer.offset.checked_sub(&delta)?.to_offset_term()?,
        ))
    }

    /// The terms of the place that `pointer` is known to be at among the
    /// pointers the caller passed in, each as an address of its own. One names
    /// the object the place is written in; the rest are indices. Reads the
    /// class relation and the sum it gives.
    pub(in crate::kernel) fn passed_place_terms(&self, pointer: &Address) -> Vec<Address> {
        let state = self.state.lock().expect("equality graph");
        let place = || {
            let at = state.canonical(pointer)?;
            let (outside, delta) = state.find(&AddressBase::ExternalArgument);
            (at.representative == outside).then(|| at.offset.checked_sub(&delta))?
        };
        let terms = place().map(|place| place.terms).unwrap_or_default();
        let terms = terms.into_iter().filter_map(|(atom, coefficient)| {
            let mut term = AffineOffset::default();
            term.terms.insert(atom, coefficient);
            Some(Address::new(
                AddressBase::ExternalArgument,
                term.to_offset_term()?,
            ))
        });
        terms.collect()
    }

    /// Preserve a supplier's base spelling for a constant byte displacement.
    /// The trusted affine class relation answers without enumerating names;
    /// keeping the base first also preserves external-argument object tokens.
    pub(in crate::kernel) fn pointer_at_constant_base(
        &self,
        pointer: &Address,
        base: &Address,
    ) -> Option<Address> {
        let state = self.state.lock().expect("equality graph");
        let point = state.canonical(pointer)?;
        let origin = state.canonical(base)?;
        if point.representative != origin.representative {
            return None;
        }
        let displacement = i64::try_from(point.offset.constant_difference(&origin.offset)?).ok()?;
        Some(base.with_offset(AddressOffset::add(
            base.offset.clone(),
            AddressOffset::constant(displacement),
        )))
    }

    /// Align the explicit address expression to a supplier's base. A term
    /// such as q + i retains i when the graph knows q = p, including when
    /// p and q are offsets within the same external-argument block. Work is
    /// bounded by the queried expression; no class members are enumerated.
    pub(in crate::kernel) fn pointer_at_base(
        &self,
        pointer: &Address,
        base: &Address,
    ) -> Option<Address> {
        self.at_constant_distance(pointer, base)
            .or_else(|| self.pointer_at_base_with_spelling(pointer, base, true))
    }

    fn at_constant_distance(&self, pointer: &Address, base: &Address) -> Option<Address> {
        let distance = self.constant_distance(pointer, base)?;
        if distance == 0 {
            return Some(base.clone());
        }
        Some(base.with_offset(AddressOffset::add(
            base.offset.clone(),
            AddressOffset::constant(distance),
        )))
    }

    /// [`Self::constant_gap`] where the two name places in one block by different
    /// symbolic offsets: `q + 12` is 16 after `p` when `q = p + 4`. A distance
    /// with a symbolic part is not looked for, so no index loses its bounds.
    fn constant_distance(&self, pointer: &Address, base: &Address) -> Option<i64> {
        // One already written from `base` keeps its own index: a range cut at
        // `p[2]` could not take back the `p[i]` that the call returns.
        if pointer.base != base.base || pointer.offset_from_base(base).is_some() {
            return None;
        }
        let (pointer_part, _) = constant_part(&pointer.offset);
        let (base_part, _) = constant_part(&base.offset);
        if pointer_part == base_part
            || pointer_part.as_const().is_some()
            || base_part.as_const().is_some()
        {
            return None;
        }
        self.constant_gap(pointer, base)
    }

    /// `offset` with each 32-bit index the facts give a value written as that
    /// many bytes, constants last. One lookup for each index in it.
    fn known_indices_in(&self, offset: &AddressOffset) -> AddressOffset {
        use crate::kernel::assumptions::SignedConstantResolution::Known;
        let (mut pending, mut kept, mut bytes) = (vec![offset], Vec::new(), 0_i64);
        while let Some(part) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let known = match part.view() {
                OffsetView::Add(left, right) => {
                    pending.extend([right, left]);
                    continue;
                }
                OffsetView::Constant(bytes) => Some(bytes),
                OffsetView::Int32Scaled { index, byte_width } => self
                    .scalar_normalization_class_view(index.operand_view())
                    .and_then(|(_, constant)| match constant {
                        Known(index) => index.checked_mul(byte_width),
                        _ => None,
                    }),
                _ => None,
            };
            match known.and_then(|known| bytes.checked_add(known)) {
                Some(sum) => bytes = sum,
                None => kept.push(part.clone()),
            }
        }
        kept.into_iter()
            .chain([AddressOffset::constant(bytes)])
            .reduce(AddressOffset::add)
            .expect("the constant part")
    }

    /// How many bytes `pointer` is after `base`, whichever names they are written
    /// from: both displacements are constants from one class. Bytes only: it
    /// carries no index, bounds or authority from one name to the other.
    pub(in crate::kernel) fn constant_gap(&self, pointer: &Address, base: &Address) -> Option<i64> {
        let (pointer_root, pointer_bytes) = undisplaced_in(self, pointer);
        let (base_root, base_bytes) = undisplaced_in(self, base);
        (pointer_root == base_root || self.are_equal(&pointer_root, &base_root))
            .then(|| pointer_bytes.checked_sub(base_bytes))
            .flatten()
            .and_then(|gap| i64::try_from(gap).ok())
    }

    /// Keep the wide producer's source index when borrowing from a wide range.
    /// The class retains at most one producer per width; no aliases are searched.
    pub(in crate::kernel) fn pointer_at_base_with_wide_index(
        &self,
        pointer: &Address,
        base: &Address,
    ) -> Option<Address> {
        if let Some(aligned) = self.at_constant_distance(pointer, base) {
            return Some(aligned);
        }
        // A native step from a captured cursor has its own wide offset,
        // but aligning that offset alone can select a narrow spelling of
        // the cursor. Retain the cursor's native producer before adding
        // the original step. Bounds still apply to the complete result.
        if pointer.base != base.base
            && matches!(
                pointer.offset.view(),
                OffsetView::Int64Scaled { unsigned: true, .. }
            )
        {
            let cursor = pointer.with_offset(AddressOffset::constant(0));
            if let Some(spelling) = self.wide_additive_address(&cursor)
                && let Some(aligned) = self.pointer_at_base_with_spelling(&spelling, base, false)
            {
                return Some(aligned.with_offset(AddressOffset::add(
                    aligned.offset.clone(),
                    pointer.offset.clone(),
                )));
            }
        }
        let pointer_spelling = self.wide_additive_address(pointer);
        if let Some(spelling) = pointer_spelling
            .as_ref()
            .filter(|spelling| spelling.base == base.base)
            && let Some(aligned) = self.pointer_at_base_with_spelling(spelling, base, false)
        {
            return Some(aligned);
        }
        // A byte lane of a symbolic cursor has a constant offset. Prefer the
        // cursor's retained producer at the supplier base over an incidental
        // intermediate-base alias of the lane itself, then restore the exact
        // byte displacement. Containment still checks the resulting native
        // index and its non-wrapping addition.
        if let Some(bytes) = pointer.offset.as_const().filter(|bytes| *bytes != 0) {
            let cursor = pointer.with_offset(AddressOffset::constant(0));
            if let Some(spelling) = self.wide_additive_address(&cursor)
                && (pointer_spelling.is_none() || spelling.base == base.base)
                && let Some(aligned) = self.pointer_at_base_with_spelling(&spelling, base, false)
            {
                return Some(aligned.with_offset(AddressOffset::add(
                    aligned.offset.clone(),
                    AddressOffset::constant(bytes),
                )));
            }
        }
        if let Some(spelling) = pointer_spelling
            && let Some(aligned) = self.pointer_at_base_with_spelling(&spelling, base, false)
        {
            return Some(aligned);
        }
        self.pointer_at_base(pointer, base)
    }

    fn pointer_at_base_with_spelling(
        &self,
        pointer: &Address,
        base: &Address,
        allow_spelling: bool,
    ) -> Option<Address> {
        if self.are_equal(pointer, base) {
            return Some(base.clone());
        }
        if let OffsetView::Add(left, right) = pointer.offset.view() {
            for (part, rest) in [(left, right), (right, left)] {
                let part = pointer.with_offset(part.clone());
                if let Some(aligned) =
                    self.pointer_at_base_with_spelling(&part, base, allow_spelling)
                {
                    // Only a graph-checked base replacement or block relation
                    // changes coordinates. Adding the original rest preserves
                    // the exact byte displacement and its no-wrap obligations.
                    if aligned.offset == base.offset {
                        return Some(aligned.with_offset(AddressOffset::add(
                            aligned.offset.clone(),
                            rest.clone(),
                        )));
                    }
                }
            }
            // Keep an explicit additive query in its original coordinates when
            // neither operand is the supplier base. Reassociating a shifted
            // range here would hide the source index from its checked bounds.
            return self.pointer_in_block(pointer, &base.base);
        }
        // A captured interior pointer has no additive spine of its own.
        // Its class's retained producer expression carries that spine without
        // recovering aliases from ambient premises or flattening read tokens.
        // Expand at most one retained spelling per path: a zero displacement
        // may equate an additive expression with its own base.
        if allow_spelling
            && let Some(spelling) = self.additive_address(pointer)
            && let Some(aligned) = self.pointer_at_base_with_spelling(&spelling, base, false)
        {
            return Some(aligned);
        }
        let state = self.state.lock().expect("equality graph");
        let point = state.canonical(pointer)?;
        let origin = state.canonical(base)?;
        if point.representative != origin.representative {
            return None;
        }
        // A captured pointer may have no additive spine. Cancel the trusted
        // coordinates and retain the supplier base instead of flattening it
        // into unrelated opaque pointer-read tokens in the containing block.
        let displacement = point.offset.checked_sub(&origin.offset)?.to_offset_term()?;
        Some(base.with_offset(AddressOffset::add(base.offset.clone(), displacement)))
    }

    /// A contradiction maintained as typed classes merge: unequal scalar
    /// constants, including through model getters, or two constructors of
    /// one model class. No term registration or fact scan.
    pub(in crate::kernel) fn has_scalar_constant_conflict(&self) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .has_scalar_constant_conflict()
    }

    /// Whether term classes have established any nontrivial equivalence.
    /// Callers can avoid interning unrelated query terms in an empty graph.
    pub(in crate::kernel) fn has_term_equivalences(&self) -> bool {
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .has_equivalences()
    }

    /// Whether registered addresses in this affine block class are fully
    /// described by affine coordinates. A false answer means unknown coverage,
    /// not disequality. Metadata follows term dependencies and pointer relabels;
    /// unrelated scalar classes do not disable the query's interval fragment.
    pub(in crate::kernel) fn affine_addresses_complete(&self, block: &AddressBase) -> bool {
        let state = self.state.lock().expect("equality graph");
        let (block, _) = state.find(block);
        state.terms.affine_addresses_complete(&block)
    }

    /// Query the maintained closure, registering supported load applications
    /// on demand. A false answer means equality is not established here,
    /// not that the operands are unequal. No frame or heuristic search runs.
    pub(in crate::kernel) fn are_equal(&self, left: &Address, right: &Address) -> bool {
        if left == right {
            return true;
        }
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, [left, right]);
        // At an unclassed ordinary base, equality is just offset equality.
        // Avoid registering pointer/address nodes for unrelated field checks.
        // Load blocks still need application registration and congruence.
        let is_load_block = match &left.base {
            AddressBase::Load(_) => true,
            AddressBase::Symbolic(variable) => crate::kernel::is_load_variable(variable),
            _ => false,
        };
        if left.base == right.base
            && !is_load_block
            && !state.parent.contains_key(&left.base)
            && !state.members.contains_key(&left.base)
        {
            // With no offset merges, known equality is only reflexivity
            // (handled above). Explicit offset normalization remains available
            // through `are_offsets_equal`; ordinary unrelated field checks
            // must not pay for it before their separation check.
            return state.terms.has_equivalences()
                && state.terms.are_equal(&left.offset, &right.offset);
        }
        state.register_blocks([left.base.clone(), right.base.clone()]);
        // Different classes cannot meet by offset normalization. In
        // particular, do not traverse an unrelated allocation's offset just
        // to discover that its block has no equality with the query's block.
        let (left_rep, left_delta) = state.find(&left.base);
        let (right_rep, right_delta) = state.find(&right.base);
        if left_rep != right_rep {
            return false;
        }
        let affine_equal = match (
            AffineOffset::of(&left.offset).and_then(|offset| left_delta.checked_add(&offset)),
            AffineOffset::of(&right.offset).and_then(|offset| right_delta.checked_add(&offset)),
        ) {
            (Some(left), Some(right)) => left == right,
            _ => false,
        };
        if affine_equal {
            return true;
        }
        if state.offsets_equal_in_class(left, right, &left_delta, &right_delta) {
            return true;
        }
        if !state.terms.has_equivalences() {
            return false;
        }
        // The same address applications carry exact pointer premises and
        // offset congruence. Preserve the raw applications even when a block
        // displacement has no offset spelling (for example, -offset_variable).
        let left = state.register_pointer_address(left);
        let right = state.register_pointer_address(right);
        state.terms.class_root(left) == state.terms.class_root(right)
    }

    /// Ask whether two pointer-typed reads in the same defining state
    /// must have the same value. The application nodes are query terms: this
    /// does not change the representation of either loaded `ProgramValue`.
    /// Callers must supply the addresses and state of actual pointer reads;
    /// decoding a storage-relative pointer value as a load is ambiguous with
    /// ordinary indexed pointer arithmetic.
    #[cfg(test)]
    pub(in crate::kernel) fn are_pointer_loads_equal(
        &self,
        memory: &crate::kernel::SharedMemory,
        left_address: &Address,
        right_address: &Address,
    ) -> bool {
        self.are_equal(
            &Address::loaded_value(memory, left_address),
            &Address::loaded_value(memory, right_address),
        )
    }

    /// Query explicit offset equality, addition and int32 scaling congruence.
    /// This fragment does not solve arithmetic or perform cancellation.
    pub(in crate::kernel) fn are_offsets_equal(
        &self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> bool {
        if left == right {
            return true;
        }
        // Offset addition is exact byte arithmetic. Its affine form catches
        // reordering and regrouping without a premise or term-class merge.
        if let (Some(left), Some(right)) = (AffineOffset::of(left), AffineOffset::of(right))
            && left == right
        {
            return true;
        }
        let mut state = self.state.lock().expect("equality graph");
        state.terms.are_equal(left, right)
    }

    pub(in crate::kernel) fn are_algebraic_equal<'a>(
        &self,
        left: impl Into<AlgebraicOperand<'a>>,
        right: impl Into<AlgebraicOperand<'a>>,
    ) -> bool {
        let (left, right) = (left.into(), right.into());
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, [], [left, right], []);
        let equal = state.terms.are_algebraic_equal(left, right);
        state.close(Vec::new());
        equal
    }

    pub(in crate::kernel) fn provenance_equal(&self, left: &Address, right: &Address) -> bool {
        if left == right {
            return true;
        }
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, [left, right]);
        state.register_blocks([left.base.clone(), right.base.clone()]);
        let equal = state.terms.provenance_equal(left, right);
        state.close(Vec::new());
        equal
    }

    pub(in crate::kernel) fn pointer_value_representative(&self, value: &Pointer) -> Pointer {
        let mut state = self.state.lock().expect("equality graph");
        self.register_logical_read_values(&mut state, value.pointers());
        state.register_blocks(value.pointers().map(|p| p.base.clone()));
        state.close(Vec::new());
        state.terms.pointer_value_representative(value)
    }

    pub(in crate::kernel) fn add_pointer_equality(&mut self, left: &Pointer, right: &Pointer) {
        self.add_equality(left.address(), right.address());
        if left.address().base == right.address().base {
            self.add_offset_equality(&left.address().offset, &right.address().offset);
        }
        let mut state = self.state.lock().expect("equality graph");
        let changed = state.terms.add_pointer_equality(left, right);
        state.close(Vec::new());
        if changed {
            state.remember_input(inputs::Input::Other);
        }
    }

    pub(in crate::kernel) fn known_stored_algebraic_constructor(
        &self,
        model: AlgebraicOperand<'_>,
    ) -> Option<crate::kernel::StoredAlgebraicTerm> {
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, [], [model], []);
        let constructor = state.terms.known_algebraic_constructor(model);
        state.close(Vec::new());
        constructor
    }

    pub(in crate::kernel) fn add_algebraic_equality<'a>(
        &mut self,
        left: impl Into<AlgebraicOperand<'a>>,
        right: impl Into<AlgebraicOperand<'a>>,
    ) -> bool {
        let (left, right) = (left.into(), right.into());
        if !algebraic_operand_well_formed(left) || !algebraic_operand_well_formed(right) {
            return false;
        }
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        self.register_expression_operands(&mut state, [], [left, right], []);
        let changed = state.terms.add_algebraic_equality(left, right);
        state.close(Vec::new());
        if changed {
            state.remember_input(inputs::Input::Other);
        }
        changed
    }

    /// Query int32 equality, addition and registered same-state load congruence.
    /// A false answer is unknown. Integer operators use typed operand classes.
    pub(in crate::kernel) fn are_int32_equal<'a>(
        &self,
        left: impl Into<MachineOperandView<'a>>,
        right: impl Into<MachineOperandView<'a>>,
    ) -> bool {
        let operands = [left.into(), right.into()];
        if same_graph_operand(operands) {
            return true;
        }
        let roots = selected_graph_operands(MachineIntegerType::Int32, operands);
        if roots[0] == roots[1] {
            return true;
        }
        let views = roots.each_ref().map(MachineOperandView::Shared);
        let mut state = self.state.lock().expect("equality graph");
        if let Some(equal) = state.terms.existing_int32_atom_equality(views) {
            return equal;
        }
        if roots.iter().any(|root| root.plain_word_depth().is_none()) {
            self.register_expression_operands(&mut state, views, [], []);
        }
        let [a, b] = state
            .terms
            .machine_classes(crate::kernel::CarrierWidth::Bits32, views);
        state.close(Vec::new());
        a == b || state.terms.scalar_class_root(a) == state.terms.scalar_class_root(b)
    }

    fn expression_pointer_operands<'a>(
        machine: impl IntoIterator<Item = MachineOperandView<'a>>,
        algebraic: impl IntoIterator<Item = AlgebraicOperand<'a>>,
        integer: impl IntoIterator<Item = IntegerOperand<'a>>,
        pointer_calls: impl IntoIterator<Item = &'a SharedPureApplication>,
        shared_seen: &mut crate::persistent::PersistentSet<u64>,
    ) -> Vec<Address> {
        use crate::kernel::primitives::ApplicationArgumentView;
        enum Work<'a> {
            SharedMachine(&'a crate::kernel::KernelTerm),
            Machine(MachineOperandView<'a>),
            Algebraic(&'a AlgebraicTerm),
            ArgumentRoot(&'a crate::kernel::KernelTerm),
            Integer(&'a crate::kernel::IntegerTerm),
            IntegerRoot(&'a crate::kernel::KernelTerm),
            Value(&'a ProgramValue),
            Argument(&'a PureFunctionArgument),
        }
        fn argument_work(input: ApplicationArgumentView<'_>) -> Option<Work<'_>> {
            match input {
                ApplicationArgumentView::Descriptor(argument) => Some(Work::Argument(argument)),
                ApplicationArgumentView::Scalar(value) => {
                    if value.is_pointer_integer() {
                        return None;
                    }
                    MachineIntegerType::from_program_type(value.program_type())?;
                    Some(Work::SharedMachine(
                        value.written_operand_root().expect("machine slot"),
                    ))
                }
            }
        }

        // Arithmetic literals and ordinary binders cannot name a read or an
        // address. Only enqueue children that the pointer walk can register.
        fn machine_child(operand: MachineOperandView<'_>) -> Option<Work<'_>> {
            if let MachineOperandView::Shared(root) = operand
                && root.plain_word_depth().is_some()
            {
                return None;
            }
            match operand.written_leaf() {
                Some(crate::kernel::WrittenMachineLeaf::Variable(id))
                    if crate::kernel::is_load_variable(&id) => {}
                Some(_) => return None,
                None => {}
            }
            Some(match operand {
                MachineOperandView::Shared(term) => Work::SharedMachine(term),
            })
        }
        let mut pointers = Vec::new();
        let mut pending: Vec<_> = machine.into_iter().filter_map(machine_child).collect();
        pending.extend(algebraic.into_iter().map(|term| match term {
            AlgebraicOperand::Written(term) => Work::Algebraic(term),
            AlgebraicOperand::Root(root) => Work::ArgumentRoot(root),
        }));
        // Every Integer root is walked from its root, one item per node as
        // the native walk does, never through a native reading.
        fn integer_child(root: &crate::kernel::KernelTerm) -> Work<'_> {
            Work::IntegerRoot(root)
        }
        pending.extend(integer.into_iter().map(|operand| match operand {
            IntegerOperand::Native(term) => Work::Integer(term),
            IntegerOperand::Root(root) => integer_child(root),
        }));
        for call in pointer_calls {
            pending.extend(call.argument_views().filter_map(argument_work));
        }
        let mut argument_seen = std::collections::HashSet::new();
        let mut integer_seen = std::collections::BTreeSet::new();
        while let Some(work) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match work {
                // Register only unconditional addresses. A match, a
                // conditional or a Boolean cast supplies no independent
                // premise about its children. An application, including
                // one with no native spelling, exposes its actual slots.
                Work::ArgumentRoot(root) => {
                    use crate::kernel::primitives::structure::{Head as H, Payload, Read};
                    use crate::kernel::{KernelType as T, ProgramType as P};
                    if !argument_seen.insert(root.id()) {
                        continue;
                    }
                    if let Some(slot) = root.written_scalar_slot() {
                        pending.extend(argument_work(ApplicationArgumentView::Scalar(slot)));
                        continue;
                    }
                    if let Some(argument) = root.written_argument() {
                        pending.push(Work::Argument(argument));
                        continue;
                    }
                    let layer = root.node().layer();
                    match (root.ty(), layer.head) {
                        (T::Algebraic(_), H::Input(Payload::Read(Read::Algebraic(read)))) => {
                            if let Ok(address) = read.parts().1.written() {
                                pointers.push(address.clone());
                            }
                        }
                        (T::Algebraic(_), H::AlgebraicCall(call)) => {
                            for slot in layer.slots() {
                                pending.push(match &call.shared_machine_arguments[slot.index] {
                                    Some(value) => Work::SharedMachine(value.producer()),
                                    None => Work::ArgumentRoot(slot.value),
                                });
                            }
                        }
                        (T::Algebraic(_), H::Constructor(_))
                        | (T::ArrayRef(_), H::Array(_))
                        | (T::Program(_), H::Parameter) => {
                            pending
                                .extend(layer.slots().map(|slot| Work::ArgumentRoot(slot.value)));
                        }
                        (T::Integer, _) => pending.push(integer_child(root)),
                        (T::Program(_), _) if let Some(pointer) = root.pointer_payload() => {
                            if let Ok(address) = pointer.node().address.written() {
                                pointers.push(address.clone());
                            }
                        }
                        (T::Program(P::Bool | P::Void | P::Float32 | P::Float64), _) => {}
                        (T::Program(ty), _)
                            if MachineIntegerType::from_program_type(*ty).is_some() =>
                        {
                            pending.push(Work::SharedMachine(root))
                        }
                        _ => {}
                    }
                }
                // As in the native walk, arithmetic visits its arguments, an
                // observation its machine word and a call its arguments;
                // literals, variables, conditionals, folds and matches have
                // nothing to register.
                Work::IntegerRoot(root) => {
                    use crate::kernel::KernelTermNode as N;
                    if !integer_seen
                        .insert(crate::kernel::SharedIntegerTerm::from_root(root.clone()))
                    {
                        continue;
                    }
                    match root.node() {
                        N::IntegerOperation { arguments, .. } => {
                            pending.extend(arguments.iter().map(integer_child))
                        }
                        N::MachineObservation { operand, .. } => {
                            pending.push(Work::SharedMachine(operand))
                        }
                        N::Call { .. } => {
                            if let Some(application) = root.captured_machine_application() {
                                pending
                                    .extend(application.argument_views().filter_map(argument_work));
                            } else {
                                pending.extend(
                                    root.node()
                                        .layer()
                                        .slots()
                                        .map(|slot| Work::ArgumentRoot(slot.value)),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                Work::Integer(term) => {
                    use crate::kernel::IntegerTerm as I;
                    if !integer_seen.insert(crate::kernel::SharedIntegerTerm::intern(term.clone()))
                    {
                        continue;
                    }
                    match term {
                        I::Machine(value) => pending.push(Work::SharedMachine(value.producer())),
                        I::Negate(value) => pending.push(integer_child(value.root())),
                        I::Add(a, b)
                        | I::Subtract(a, b)
                        | I::Multiply(a, b)
                        | I::TruncatingQuotient(a, b)
                        | I::TruncatingRemainder(a, b) => {
                            pending.extend([integer_child(a.root()), integer_child(b.root())])
                        }
                        I::PureFunctionApplication(application) => {
                            pending.extend(application.argument_views().filter_map(argument_work))
                        }
                        // Match/fold bodies have their own binding scope.
                        _ => {}
                    }
                }
                Work::Algebraic(term) => match &term.node {
                    AlgebraicTermNode::Constructor { fields, .. } => {
                        for field in fields {
                            match field {
                                AlgebraicValue::Program(value) => pending.push(Work::Value(value)),
                                AlgebraicValue::Algebraic(term) => {
                                    pending.push(Work::Algebraic(term))
                                }
                                AlgebraicValue::Integer(term) => pending.push(Work::Integer(term)),
                            }
                        }
                    }
                    AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
                        pending.extend(arguments.iter().map(Work::Argument));
                    }
                    AlgebraicTermNode::MemoryLoad { pointer, .. } => {
                        pointers.push((**pointer).clone());
                    }
                    // Binder-bearing match bodies remain opaque.
                    _ => {}
                },
                Work::Argument(argument) => match argument {
                    PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(
                        value,
                    )) => {
                        pending.push(Work::SharedMachine(value.producer()));
                    }
                    crate::kernel::program_argument!(value)
                    | PureFunctionArgument::ArrayRef { pointer: value, .. } => {
                        pending.push(Work::Value(value))
                    }
                    PureFunctionArgument::Algebraic(term) => pending.push(match term.root() {
                        Some(root) => Work::ArgumentRoot(root),
                        None => Work::Algebraic(term.old_form()),
                    }),
                    PureFunctionArgument::Integer(term) => pending.push(integer_child(term.root())),
                },
                Work::Value(value) => match value {
                    ProgramValue::Pointer(pointer) => pointers.push(pointer.address().clone()),
                    ProgramValue::Bool(t) => pending.push(Work::SharedMachine(t.operand_root())),
                    value @ (ProgramValue::Int32(_)
                    | ProgramValue::UInt32(_)
                    | ProgramValue::Int8(_)
                    | ProgramValue::UInt8(_)
                    | ProgramValue::Int16(_)
                    | ProgramValue::UInt16(_)
                    | ProgramValue::Int128(_)
                    | ProgramValue::UInt128(_)) => {
                        let (_, MachineOperandView::Shared(root)) =
                            value.written_integer_operand().expect("wide integer");
                        pending.push(Work::SharedMachine(root));
                    }
                    ProgramValue::Int64(word) => {
                        pending.push(Work::SharedMachine(word.operand_root()))
                    }
                    ProgramValue::UInt64(word) => {
                        pending.push(Work::SharedMachine(word.operand_root()))
                    }
                    ProgramValue::Parameter(term) => pending.push(Work::Algebraic(term)),
                    _ => {}
                },
                Work::SharedMachine(term) => {
                    use crate::kernel::KernelTermNode as N;
                    if term.plain_word_depth().is_some() || shared_seen.contains(&term.id()) {
                        continue;
                    }
                    *shared_seen = shared_seen.with_value(term.id());
                    // Plain shared arithmetic can contain pointers only through
                    // registered load names. Its syntax summary is independent
                    // of this branch, so skip a pointer-free prefix without
                    // installing every node again in each sibling context.
                    // Integer conversions can contain other pointer-bearing
                    // payloads and retain the ordinary scoped walk below.
                    if !term.has_machine_reads()
                        && !term.has_machine_conversions()
                        && crate::kernel::shared_machine_syntax_variables(term, || {
                            crate::instrumentation::record_deterministic_work(1);
                            true
                        })
                        .is_some_and(|variables| {
                            let range = crate::kernel::eval::LOAD_VARIABLE_RANGE;
                            variables
                                .get_greater_than(&Variable(range.start - 1))
                                .is_none_or(|variable| {
                                    !crate::kernel::eval::is_load_variable(variable)
                                })
                        })
                    {
                        continue;
                    }
                    match term.node() {
                        N::MachineBinary { arguments, .. } => {
                            pending.extend(arguments.iter().map(Work::SharedMachine))
                        }
                        N::MachineUnary { operand, .. } | N::MachineCast { operand, .. } => {
                            pending.push(Work::SharedMachine(operand))
                        }
                        N::Variable(_) => {
                            let leaf = MachineOperandView::Shared(term);
                            if let Some((_, pointer)) =
                                terms::uint64_read(leaf).or_else(|| terms::int32_read(leaf))
                            {
                                pointers.push(pointer);
                            }
                        }
                        N::MemoryLoad { .. } => {
                            let (_, address, _) = MachineOperandView::Shared(term)
                                .written_read_parts()
                                .expect("integer read");
                            pointers.push(address.clone());
                        }
                        N::IntegerAddress { address, .. } => {
                            pointers.push(address.written().expect("integer address").clone());
                        }
                        N::MachineLiteral(_) | N::ThreadHandle(_) => {}
                        // Native pointer discovery treats conditionals, Boolean
                        // casts and folds as opaque; do not inspect their children.
                        N::MachineWordCall { .. }
                        | N::If { .. }
                        | N::BoolCast { .. }
                        | N::Fold(_)
                        | N::Match(_)
                        | N::FloatConvert { .. }
                        | N::ApplicationCount(_) => {}
                        N::IntegerToMachine { .. } => {
                            let (_, integer) = MachineOperandView::Shared(term)
                                .integer_conversion()
                                .expect("Integer conversion");
                            if let N::MachineObservation { operand: word, .. } = integer.node()
                                && word.is_shared_machine_operand()
                            {
                                pending.push(Work::SharedMachine(word));
                            } else if !integer.is_mathematical_integer() {
                                pending.push(integer_child(integer));
                            }
                        }
                        N::Call { arguments, .. } => {
                            if let Some(call) = term.captured_machine_application() {
                                pending.extend(call.argument_views().filter_map(argument_work));
                            } else {
                                pending.extend(arguments.iter().map(Work::ArgumentRoot));
                            }
                        }
                        // A word call is opaque. Its slots supply no independent pointer premises.
                        node if node.written_word_slots().is_some() => {}
                        N::MachineObservationInput { observation, .. } => {
                            pending.push(Work::SharedMachine(observation.producer()))
                        }
                        N::WrittenMachine(_) => {
                            pending.push(Work::Machine(MachineOperandView::Shared(term)))
                        }
                        N::ImportedScalar(input) => {
                            if MachineIntegerType::from_program_type(input.carrier()).is_some() {
                                pending.push(Work::Machine(MachineOperandView::Shared(term)));
                            }
                        }
                        _ => unreachable!("shared machine operand fragment"),
                    }
                }
                Work::Machine(operand) => {
                    if let Some((_, arguments)) = operand.mixed_call() {
                        pending.extend(arguments.filter_map(argument_work));
                    } else if let Some((_, _, children)) = operand.binary() {
                        pending.extend(children.into_iter().filter_map(machine_child));
                    } else if let Some((_, _, child)) = operand.unary() {
                        pending.extend(machine_child(child));
                    } else if let Some((_, _, _, child)) = operand.cast() {
                        pending.extend(machine_child(child));
                    } else if let Some((_, value)) = operand.integer_conversion() {
                        pending.push(integer_child(value));
                    } else if let Some((_, pointer)) =
                        terms::uint64_read(operand).or_else(|| terms::int32_read(operand))
                    {
                        pointers.push(pointer);
                    } else if let Some(address) = operand.integer_address() {
                        pointers.push(address.written().expect("integer address").clone());
                    }
                }
            }
        }
        pointers
    }

    fn register_expression_operands<'a>(
        &self,
        state: &mut EqualityGraphState,
        machine: impl IntoIterator<Item = MachineOperandView<'a>>,
        algebraic: impl IntoIterator<Item = AlgebraicOperand<'a>>,
        integer: impl IntoIterator<Item = IntegerOperand<'a>>,
    ) {
        let pointers = Self::expression_pointer_operands(
            machine,
            algebraic,
            integer,
            [],
            &mut state.registered_shared_pointer_operands,
        );
        if pointers.is_empty() {
            return;
        }
        self.register_logical_read_values(state, pointers.iter());
        state.register_blocks(pointers.iter().map(|pointer| pointer.base.clone()));
        for pointer in pointers {
            state.register_pointer_address(&pointer);
        }
        state.close(Vec::new());
    }

    /// Recover one typed handle witness from the selected word's equality
    /// class. Only an owned completion authorizes a join.
    pub(in crate::kernel) fn thread_handle_for_word<'a>(
        &self,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Option<crate::kernel::ThreadHandleId> {
        self.with_wide_classes([term.into()], |terms, [id]| {
            terms.thread_handle_of_class(id)
        })
    }

    pub(in crate::kernel) fn numeric_pointer_words_equal(
        &self,
        left: &Address,
        right: &Address,
    ) -> bool {
        let [a, b] = [left, right].map(crate::kernel::KernelTerm::integer_pointer_word);
        self.are_uint64_equal(
            MachineOperandView::Shared(&a),
            MachineOperandView::Shared(&b),
        )
    }

    pub(in crate::kernel) fn are_uint64_equal<'a>(
        &self,
        left: impl Into<MachineOperandView<'a>>,
        right: impl Into<MachineOperandView<'a>>,
    ) -> bool {
        let operands = [left.into(), right.into()];
        same_graph_operand(operands)
            || self.with_wide_classes(operands, |terms, [a, b]| {
                terms.class_root(a) == terms.class_root(b)
            })
    }

    fn with_wide_classes<const N: usize, R>(
        &self,
        operands: [MachineOperandView<'_>; N],
        query: impl FnOnce(&terms::TermClasses, [u64; N]) -> R,
    ) -> R {
        let roots = selected_graph_operands(MachineIntegerType::UInt64, operands);
        let views = roots.each_ref().map(MachineOperandView::Shared);
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, views, [], []);
        let ids = state
            .terms
            .machine_classes(crate::kernel::CarrierWidth::Bits64, views);
        state.close(Vec::new());
        query(&state.terms, ids)
    }

    /// Files `pointer` as an endpoint of a stated pointer equality, so
    /// `stated_pointers` finds it from any equal pointer. The pointer it was
    /// computed from is filed in its own class: `p + i == q + i` also makes
    /// `p` and `q` equal, and names neither.
    pub(in crate::kernel) fn record_stated_pointer(&self, pointer: &Address) {
        let root = pointer.object_base();
        let computed = (root != *pointer).then_some(&root);
        let displacement = pointer.offset_from_base(&root);
        if displacement.and_then(|offset| offset.as_const()).is_none() {
            let mut state = self.state.lock().expect("equality graph");
            state.terms.record_indexed_from(&root, pointer);
        }
        for pointer in std::iter::once(pointer).chain(computed) {
            let address = self.register_address(pointer);
            let mut state = self.state.lock().expect("equality graph");
            state
                .terms
                .record_stated_pointer(address.0, pointer.clone());
        }
    }

    /// Files the starts of the padded objects a memory holds with them, by
    /// what changed since the last memory asked about.
    pub(in crate::kernel) fn file_padded_starts(&self, objects: &PaddedObjectMap) {
        let entering = {
            let mut state = self.state.lock().expect("equality graph");
            state.terms.padded_starts_to_file(objects)
        };
        for start in &entering {
            self.record_stated_pointer(start);
        }
    }

    pub(in crate::kernel) fn has_stated_pointers(&self) -> bool {
        let state = self.state.lock().expect("equality graph");
        state.terms.has_stated_endpoints()
    }

    /// Whether a stated pointer equality names an address computed from
    /// `root` by an index. One at a constant distance is found from `root`
    /// itself ([`Self::aliased_pointers_on_line_of`]).
    pub(in crate::kernel) fn states_equality_by_index_from(&self, root: &Address) -> bool {
        let state = self.state.lock().expect("equality graph");
        state.terms.indexed_from(root).is_some()
    }

    pub(in crate::kernel) fn has_pointers_stated_by_index(&self) -> bool {
        let state = self.state.lock().expect("equality graph");
        state.terms.has_indexed_endpoints()
    }

    /// The addresses computed from `root` by an index that stated pointer
    /// equalities name.
    pub(in crate::kernel) fn pointers_stated_by_index_from(&self, root: &Address) -> Vec<Address> {
        let state = self.state.lock().expect("equality graph");
        let pointers = state.terms.indexed_from(root);
        pointers
            .into_iter()
            .flat_map(|pointers| pointers.iter().cloned())
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .collect()
    }

    /// The endpoints of stated pointer equalities in an address class.
    pub(in crate::kernel) fn stated_pointers(&self, class: u64) -> Vec<Address> {
        let state = self.state.lock().expect("equality graph");
        let stated = state.terms.stated_endpoints_of_class(class).pointers;
        let pointers = stated.iter().cloned();
        pointers
            .inspect(|_| crate::instrumentation::record_deterministic_work(1))
            .collect()
    }

    /// Files `term` as an endpoint of a recorded true 64-bit equality, so
    /// `wide_equation_endpoints_equal_to` finds it from any equal word.
    pub(in crate::kernel) fn record_wide_equation_endpoint(&self, operand: MachineOperandView<'_>) {
        let roots = selected_graph_operands(MachineIntegerType::UInt64, [operand]);
        let views = roots.each_ref().map(MachineOperandView::Shared);
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, views, [], []);
        let [id] = state
            .terms
            .machine_classes(crate::kernel::CarrierWidth::Bits64, views);
        state.terms.record_wide_equation_endpoint(
            id,
            MachineAtom::from_operand(MachineIntegerType::UInt64, views[0]),
        );
    }

    /// Enumerate the recorded spellings in source syntax order for citation.
    pub(in crate::kernel) fn wide_equation_endpoints_equal_to(
        &self,
        term: MachineOperandView<'_>,
    ) -> Vec<MachineAtom> {
        let endpoints = self.with_wide_classes([term], |terms, [id]| {
            terms.stated_endpoints_of_class(id).words
        });
        let mut endpoints: Vec<_> = endpoints.iter().cloned().collect();
        endpoints.sort_by(|a, b| {
            crate::kernel::machine_operand_syntax_cmp(a.operand_view(), b.operand_view())
        });
        endpoints.dedup_by(|a, b| {
            crate::kernel::machine_operand_syntax_cmp(a.operand_view(), b.operand_view()).is_eq()
        });
        endpoints
    }

    pub(in crate::kernel) fn uint64_constant_view(
        &self,
        term: MachineOperandView<'_>,
    ) -> Option<u64> {
        self.with_wide_classes([term], |terms, [id]| terms.uint64_constant_of_class(id))
    }

    /// Selected explicit spellings of two numeric addresses. The maintained
    /// class metadata costs one lookup per operand, never a class enumeration.
    /// These spellings authorize byte comparisons, not pointer conversions.
    pub(in crate::kernel) fn numeric_address_spellings(
        &self,
        left: &Address,
        right: &Address,
    ) -> (Address, Address) {
        let words = [left, right].map(crate::kernel::KernelTerm::integer_pointer_word);
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(
            &mut state,
            words.each_ref().map(MachineOperandView::Shared),
            [],
            [],
        );
        // Register both before selecting: the second registration can close
        // congruence involving the first.
        state.terms.numeric_address(left);
        state.terms.numeric_address(right);
        (
            state.terms.numeric_address_spelling(left),
            state.terms.numeric_address_spelling(right),
        )
    }

    pub(in crate::kernel) fn add_uint64_equality<'a>(
        &mut self,
        left: impl Into<MachineOperandView<'a>>,
        right: impl Into<MachineOperandView<'a>>,
    ) -> bool {
        self.add_machine_equality(MachineIntegerType::Int64, [left.into(), right.into()])
    }

    /// Bounds retained on any checked equivalent int32 value. Registration
    /// visits only this term's dependencies; lookup never enumerates a class.
    pub(in crate::kernel) fn signed_int32_interval<'a>(
        &self,
        term: impl Into<MachineOperandView<'a>>,
    ) -> Option<(i64, i64)> {
        let [root] = selected_graph_operands(MachineIntegerType::Int32, [term.into()]);
        let mut state = self.state.lock().expect("equality graph");
        if !state.has_scalar_inputs
            && let Some(existing) = state.terms.existing_scalar_interval_node(&root)
        {
            return state.terms.signed_int32_interval(existing?);
        }
        let node = state.terms.shared_int32_class(&root);
        state.close(Vec::new());
        state.terms.signed_int32_interval(node)
    }

    pub(in crate::kernel) fn add_int32_equality<'a>(
        &mut self,
        left: impl Into<MachineOperandView<'a>>,
        right: impl Into<MachineOperandView<'a>>,
    ) -> bool {
        self.add_machine_equality(MachineIntegerType::Int32, [left.into(), right.into()])
    }

    fn add_machine_equality(
        &mut self,
        format: crate::kernel::MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> bool {
        let equality = inputs::MachineEquality::prepare(format, operands);
        let changed = self.apply_machine_equality(&equality);
        if changed {
            self.state
                .get_mut()
                .expect("equality graph")
                .remember_input(inputs::Input::Machine(equality));
        }
        changed
    }

    fn apply_machine_equality(&self, equality: &inputs::MachineEquality) -> bool {
        let operands = equality.views();
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        let scalar = equality.format == MachineIntegerType::Int32;
        if equality.may_have_pointer {
            self.register_expression_operands(&mut state, operands, [], []);
        }
        state.has_scalar_inputs |= scalar;
        let changed = state.terms.add_machine_equality(
            crate::kernel::CarrierWidth::of_machine_type(equality.format),
            operands,
        );
        state.close(Vec::new());
        changed
    }

    pub(in crate::kernel) fn has_any_inputs(&self) -> bool {
        let state = self.state.lock().expect("equality graph");
        state.has_scalar_inputs || state.input_history.is_some()
    }

    pub(in crate::kernel) fn are_integer_equal(
        &self,
        left: &crate::kernel::IntegerTerm,
        right: &crate::kernel::IntegerTerm,
    ) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, [], [], [left.into(), right.into()]);
        let equal = state.terms.are_integer_equal(left, right);
        state.close(Vec::new());
        equal
    }

    /// [`Self::are_integer_equal`] for shared operands, read from their roots.
    pub(in crate::kernel) fn are_shared_integer_equal(
        &self,
        left: &crate::kernel::SharedIntegerTerm,
        right: &crate::kernel::SharedIntegerTerm,
    ) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.register_expression_operands(&mut state, [], [], [left.into(), right.into()]);
        let equal = state.terms.are_shared_integer_equal(left, right);
        state.close(Vec::new());
        equal
    }

    pub(in crate::kernel) fn add_integer_equality(
        &mut self,
        left: &crate::kernel::SharedIntegerTerm,
        right: &crate::kernel::SharedIntegerTerm,
    ) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        self.register_expression_operands(&mut state, [], [], [left.into(), right.into()]);
        let changed = state.terms.add_integer_equality(left, right);
        let modular = state.terms.add_modular_integer_equality(left, right);
        let observation = native_comparison_from_integer_operands(Op::Equal, [left, right], true);
        let native = observation
            .as_ref()
            .is_some_and(|view| state.terms.admit_observation_comparison(view));
        state.has_scalar_inputs |= modular
            || (native
                && observation
                    .as_ref()
                    .is_some_and(|view| view.format.bits() <= 32));
        let changed = changed || modular || native;
        state.close(Vec::new());
        if changed {
            state.remember_input(inputs::Input::Other);
        }
        changed
    }

    fn prepare_pointer_equation(
        &self,
        state: &mut EqualityGraphState,
        pair: WrittenPointerEquality<'_>,
    ) {
        match pair {
            WrittenPointerEquality::Pointer([a, b]) => {
                self.register_logical_read_values(state, a.pointers().chain(b.pointers()));
                state.register_blocks(a.pointers().chain(b.pointers()).map(|p| p.base.clone()));
                // Late value queries need the current address-class bridges,
                // just as raw pointer equality queries do.
                state.register_pointer_address(a.address());
                state.register_pointer_address(b.address());
                state.close(Vec::new());
                // A wide pointer's count is a machine operand: the addresses
                // it reads are registered as a bitvector condition's are.
                // Nothing is visited for a thin pair.
                if a.is_wide() || b.is_wide() {
                    self.register_expression_operands(
                        state,
                        a.metadata_operands().chain(b.metadata_operands()),
                        [],
                        [],
                    );
                }
            }
            WrittenPointerEquality::Address([a, b]) => {
                self.register_logical_read_values(state, [a, b]);
                state.register_blocks([a.base.clone(), b.base.clone()]);
                state.register_pointer_address(a);
                state.register_pointer_address(b);
                state.close(Vec::new());
            }
            WrittenPointerEquality::Offset(_) => {}
        }
    }

    pub(in crate::kernel) fn knows_pointer_equation(
        &self,
        pair: WrittenPointerEquality<'_>,
        value: bool,
    ) -> bool {
        if value {
            return match pair {
                WrittenPointerEquality::Address([a, b]) => {
                    // A raw null test observes just the LP64 address. Its
                    // word may have become zero via intermediate equations.
                    // Do not merge pointer values or their provenance.
                    self.are_equal(a, b)
                        || ((a == &Address::null() || b == &Address::null())
                            && self.numeric_pointer_words_equal(a, b))
                }
                WrittenPointerEquality::Offset([a, b]) => self.are_offsets_equal(a, b),
                WrittenPointerEquality::Pointer([a, b]) => {
                    let mut state = self.state.lock().expect("equality graph");
                    self.prepare_pointer_equation(&mut state, pair);
                    state.terms.pointer_values_equal(a, b)
                }
            };
        }
        let mut state = self.state.lock().expect("equality graph");
        if !state.terms.may_know_pointer_equation(pair, value) {
            return false;
        }
        self.prepare_pointer_equation(&mut state, pair);
        let known = state.terms.knows_pointer_equation(pair, value);
        state.close(Vec::new());
        known
    }

    fn prepare_written_equality(
        &self,
        state: &mut EqualityGraphState,
        condition: &StoredConditionTerm,
    ) {
        condition.with_written_pointer_equality(|pair| self.prepare_pointer_equation(state, pair));
    }

    pub(in crate::kernel) fn add_bool_connective(
        &mut self,
        condition: crate::kernel::BooleanOperandView<'_>,
        value: bool,
    ) {
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        if let Some(variable) = condition.variable() {
            state.terms.admit_bool_binder(*variable, value);
        } else {
            state.terms.admit_bool_connective(condition, value);
        }
        state.close(Vec::new());
    }

    /// Relates the byte offset `x * K` to element `x` at stride `K` once the
    /// `int32` product of these operands is defined
    /// ([`byte_product_offsets`]); `false` for operands of another shape.
    pub(in crate::kernel) fn add_defined_byte_product(
        &mut self,
        operands: [MachineOperandView<'_>; 2],
    ) -> bool {
        let Some((product, index, stride)) = byte_product_offsets(operands) else {
            return false;
        };
        let state = self.state.get_mut().expect("equality graph");
        state
            .terms
            .admit_defined_byte_product(&product, index, stride);
        state.close(Vec::new());
        true
    }

    pub(in crate::kernel) fn add_condition(
        &mut self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        if let Some((operator, operands)) = condition.producer_view().machine_predicate() {
            return self.add_machine_predicate(condition, operator, operands, value);
        }
        let view = condition.producer_view();
        if view.float_predicate().is_some() {
            let mut state = self.state.lock().expect("equality graph");
            state.terms.admit_float_predicate(view.root(), value);
            state.close(Vec::new());
            return true;
        }
        if let Some(operands) = view.algebraic_equality_operands() {
            if value {
                return false;
            }
            let operands = operands.map(AlgebraicOperand::Root);
            let mut state = self.state.lock().expect("equality graph");
            self.register_expression_operands(&mut state, [], operands, []);
            let supported = state.terms.admit_algebraic_disequality(operands);
            state.close(Vec::new());
            return supported;
        }
        if view.pointer_term_operands().is_some() {
            self.add_bool_connective(view, value);
            return true;
        }
        if value && condition.is_pointer_equality() {
            return false;
        }
        if let Some(supported) = condition.with_written_pointer_equality(|pair| {
            let mut state = self.state.lock().expect("equality graph");
            self.prepare_pointer_equation(&mut state, pair);
            state.terms.admit_pointer_disequality(pair);
            state.close(Vec::new());
            true
        }) {
            return supported;
        }
        let Some(condition) = condition.is_pointer_equality().then_some(condition) else {
            return false;
        };
        let mut state = self.state.lock().expect("equality graph");
        self.prepare_written_equality(&mut state, condition);
        let supported = state.terms.admit_written_equality(condition, value);
        state.close(Vec::new());
        // Predicate truth is scoped state, not a value equality. Resource
        // indexes apply only admitted equations; unrelated comparisons must
        // not invalidate their checkpoints or lengthen their history walks.
        supported
    }

    fn add_machine_predicate(
        &mut self,
        field: &StoredConditionTerm,
        operator: BitvectorComparisonOp,
        operands: [MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        use crate::kernel::OverflowOperation;
        match operator {
            BitvectorComparisonOp::Overflows(
                MachineIntegerType::Int32,
                OverflowOperation::Multiply,
            ) if !value => {
                // Exact byte scaling needs its own definedness witness.
                // Its presence is independent of the predicate's truth class.
                self.add_defined_byte_product(operands);
            }
            BitvectorComparisonOp::Overflows(..) => {}
            BitvectorComparisonOp::Compare(format, relation) => {
                // A positive word equality already enters as a typed equality input.
                if value
                    && relation == CompareRelation::Equal
                    && matches!(
                        format,
                        MachineIntegerType::Int32
                            | MachineIntegerType::UInt32
                            | MachineIntegerType::Int64
                    )
                {
                    return false;
                }
                if format.bits() < 32
                    && let Some(widened) =
                        crate::kernel::machine_integer::comparison::narrow_comparison_as_int32(
                            field.producer_view(),
                        )
                {
                    self.add_condition(&widened, value);
                }
            }
        }

        with_graph_machine_operands(operands, |operands| {
            let mut state = self.state.lock().expect("equality graph");
            self.register_expression_operands(&mut state, operands, [], []);
            let supported = match operator {
                BitvectorComparisonOp::Compare(format, relation) => state
                    .terms
                    .admit_machine_comparison(format, relation, operands, value),
                BitvectorComparisonOp::Overflows(format, operation) => {
                    state
                        .terms
                        .admit_overflow(format, operation, operands, value);
                    true
                }
            };
            state.close(Vec::new());
            supported
        })
    }

    fn flush_pending_integer_comparisons(&self, state: &mut EqualityGraphState) {
        let Some(mut cursor) = state.pending_integer_comparisons.take() else {
            return;
        };
        let mut items = Vec::new();
        loop {
            items.push(cursor.clone());
            let Some(parent) = cursor.parent.clone() else {
                break;
            };
            cursor = parent;
        }
        for item in items.into_iter().rev() {
            let operands = item.operands.each_ref();
            self.register_expression_operands(
                state,
                [],
                [],
                [operands[0].into(), operands[1].into()],
            );
            if let Some(view) =
                native_comparison_from_integer_operands(item.op, operands, item.value)
            {
                state.terms.admit_observation_comparison(&view);
            }
            state
                .terms
                .admit_integer_comparison(item.op, operands, item.value);
        }
        state.close(Vec::new());
    }

    fn integer_operand_has_deep_plain_word(term: &crate::kernel::SharedIntegerTerm) -> bool {
        const MAX_EAGER_PLAIN_WORD_DEPTH: usize = 4;
        match term.node() {
            crate::kernel::IntegerNode::Machine(word) => word
                .shared_operand()
                .and_then(crate::kernel::KernelTerm::plain_word_depth)
                .is_some_and(|depth| depth > MAX_EAGER_PLAIN_WORD_DEPTH),
            _ => false,
        }
    }

    pub(in crate::kernel) fn add_integer_comparison(
        &mut self,
        op: Op,
        operands: [&crate::kernel::SharedIntegerTerm; 2],
        value: bool,
    ) {
        let [left, right] = operands;
        if matches!((op, value), (Op::Equal, true) | (Op::NotEqual, false)) {
            self.add_integer_equality(left, right);
            return;
        }
        let mut state = self.state.lock().expect("equality graph");
        if !state.has_scalar_inputs
            && state.input_history.is_none()
            && operands
                .iter()
                .any(|operand| Self::integer_operand_has_deep_plain_word(operand))
        {
            let parent = state.pending_integer_comparisons.clone();
            state.pending_integer_comparisons =
                Some(std::sync::Arc::new(PendingIntegerComparison {
                    op,
                    operands: [left.clone(), right.clone()],
                    value,
                    parent,
                }));
            return;
        }
        self.flush_pending_integer_comparisons(&mut state);
        self.register_expression_operands(&mut state, [], [], [left.into(), right.into()]);
        if let Some(view) = native_comparison_from_integer_operands(op, operands, value) {
            state.terms.admit_observation_comparison(&view);
        }
        state.terms.admit_integer_comparison(op, operands, value);
        state.close(Vec::new());
    }

    pub(in crate::kernel) fn knows_int32_add_overflow_views(
        &self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        self.knows_overflow(
            MachineIntegerType::Int32,
            crate::kernel::OverflowOperation::Add,
            operands,
            value,
        )
    }

    pub(in crate::kernel) fn knows_overflow(
        &self,
        format: MachineIntegerType,
        operation: crate::kernel::OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        with_graph_machine_operands(operands, |operands| {
            let mut state = self.state.lock().expect("equality graph");
            if format == MachineIntegerType::Int32
                && operation == crate::kernel::OverflowOperation::Add
                && let Some(known) = state.terms.existing_nested_int32_overflow(operands, value)
            {
                return known;
            }
            if !state.terms.may_know_overflow(format, operation, value) {
                return false;
            }
            self.register_expression_operands(&mut state, operands, [], []);
            let result = state
                .terms
                .knows_overflow(format, operation, operands, value);
            state.close(Vec::new());
            result
        })
    }

    pub(in crate::kernel) fn knows_bool_value(
        &self,
        condition: crate::kernel::BooleanOperandView<'_>,
        value: bool,
    ) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        if let Some(variable) = condition.variable() {
            return state.terms.knows_bool_binder(*variable, value);
        }
        let known = state.terms.knows_bool_condition(condition, value);
        state.close(Vec::new());
        known
    }

    pub(in crate::kernel) fn knows_machine_order(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        with_graph_machine_operands(operands, |operands| {
            let mut state = self.state.lock().expect("equality graph");
            self.flush_pending_integer_comparisons(&mut state);
            if !state.terms.may_know_machine_order(format, relation, value) {
                return false;
            }
            self.register_expression_operands(&mut state, operands, [], []);
            let key = state
                .terms
                .register_machine_comparison_operands(format, relation, operands);
            let known = state.terms.lookup_comparison(key, value);
            state.close(Vec::new());
            known
        })
    }

    pub(in crate::kernel) fn knows_algebraic_condition(
        &self,
        sides: [&crate::kernel::KernelTerm; 2],
        value: bool,
    ) -> bool {
        let [a, b] = sides.map(AlgebraicOperand::Root);
        if value {
            return self.are_algebraic_equal(a, b);
        }
        let mut state = self.state.lock().expect("equality graph");
        if !state.terms.may_know_algebraic_disequality() {
            return false;
        }
        self.register_expression_operands(&mut state, [], [a, b], []);
        let known = state.terms.knows_algebraic_disequality([a, b]);
        state.close(Vec::new());
        known
    }

    pub(in crate::kernel) fn knows_condition(
        &self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        // True equations are represented directly by classes, never truth
        // nodes. A miss must not register an unrelated condition application.
        if let Some(known) =
            condition.with_written_pointer_equality(|pair| self.knows_pointer_equation(pair, value))
        {
            return known;
        }
        if let Some(operands) = condition.operand_view().algebraic_equality_operands() {
            return self.knows_algebraic_condition(operands, value);
        }
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        if !state.terms.may_know_written_equality(condition, value) {
            return false;
        }
        self.prepare_written_equality(&mut state, condition);
        let known = state.terms.knows_written_equality(condition, value);
        state.close(Vec::new());
        known
    }

    pub(in crate::kernel) fn knows_machine_comparison(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let [left, right] = operands;
        if relation == CompareRelation::Equal && value {
            match format {
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                    return self.are_int32_equal(left, right);
                }
                MachineIntegerType::Int64 | MachineIntegerType::UInt64 => {
                    return self.are_uint64_equal(left, right);
                }
                _ => {}
            }
        }
        with_graph_machine_operands(operands, |operands| {
            let mut state = self.state.lock().expect("equality graph");
            self.flush_pending_integer_comparisons(&mut state);
            if format == MachineIntegerType::Int32
                && let Some(known) = state
                    .terms
                    .existing_nested_int32_order(relation, operands, value)
            {
                return known;
            }
            if !state
                .terms
                .may_know_machine_comparison(format, relation, operands, value)
            {
                return false;
            }
            self.register_expression_operands(&mut state, operands, [], []);
            let key = state
                .terms
                .register_machine_comparison_operands(format, relation, operands);
            let known = state.terms.lookup_comparison(key, value);
            state.close(Vec::new());
            known
        })
    }

    pub(in crate::kernel) fn knows_integer_comparison(
        &self,
        op: Op,
        operands: [&crate::kernel::SharedIntegerTerm; 2],
        value: bool,
    ) -> bool {
        let [left, right] = operands;
        if matches!((op, value), (Op::Equal, true) | (Op::NotEqual, false)) {
            return self.are_shared_integer_equal(left, right);
        }
        // Exact mathematical observations use the same native comparison
        // classes without constructing a boxed native condition.
        if let Some(view) = native_comparison_from_integer_operands(op, operands, true) {
            let view = if matches!(
                view.relation,
                crate::kernel::machine_integer::Relation::Less
                    | crate::kernel::machine_integer::Relation::LessEqual
            ) {
                view.widened().unwrap_or(view)
            } else {
                view
            };
            let mut state = self.state.lock().expect("equality graph");
            self.flush_pending_integer_comparisons(&mut state);
            if state.terms.may_know_observation_comparison(&view, value) {
                self.register_expression_operands(&mut state, [], [], [left.into(), right.into()]);
                let known = state.terms.knows_observation_comparison(&view, value);
                state.close(Vec::new());
                if known {
                    return true;
                }
            }
        }
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        if !state.terms.may_know_integer_comparison(op, value) {
            return false;
        }
        self.register_expression_operands(&mut state, [], [], [left.into(), right.into()]);
        let key = state
            .terms
            .register_integer_comparison_operands(op, operands);
        let known = state.terms.lookup_comparison(key, value);
        state.close(Vec::new());
        known
    }

    /// Admit an already established offset equality in this proof context.
    pub(in crate::kernel) fn add_offset_equality(
        &mut self,
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        let changed = state.terms.add_equality(left, right);
        state.close(Vec::new());
        if changed {
            state.remember_input(inputs::Input::Offset(left.clone(), right.clone()));
        }
        changed
    }

    /// Admit an equality already established in this proof context and
    /// propagate its supported congruence consequences. A same-block premise
    /// also equates its whole offsets. Returns whether any class merge
    /// occurred, not whether the supplied equality is valid.
    pub(in crate::kernel) fn add_equality(&mut self, left: &Address, right: &Address) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        self.flush_pending_integer_comparisons(&mut state);
        // A read used by a checked premise is a dependency of later queries,
        // even when those queries name only another member of its class.
        // Register these two explicit operands now; never search the ambient
        // classes for read spellings when answering a transitive query.
        self.register_logical_read_values(&mut state, [left, right]);
        state.register_blocks([left.base.clone(), right.base.clone()]);
        // The affine fragment already carries spellable base displacements.
        // Retain raw address applications only for relations whose symbolic
        // displacement cannot be expressed as a whole offset term. Without
        // these nodes, an offset-class merge cannot reach such a premise.
        let needs_raw_addresses = match (
            AffineOffset::of(&left.offset),
            AffineOffset::of(&right.offset),
        ) {
            (Some(left), Some(right)) => right.checked_sub(&left).is_some_and(|delta| {
                delta.to_offset_term().is_none()
                    || delta
                        .checked_negate()
                        .is_some_and(|reverse| reverse.to_offset_term().is_none())
            }),
            _ => true,
        };
        // External C pointers share a block. Preserve their raw addresses
        // so a transitive chain can equate two offsets in that original
        // block, independently of the affine representative's coordinates.
        let retains_addresses = left.base != right.base
            && (needs_raw_addresses
                || matches!(left.base, AddressBase::ExternalArgument)
                || matches!(right.base, AddressBase::ExternalArgument)
                || EqualityGraphState::is_storage_block(&left.base)
                || EqualityGraphState::is_storage_block(&right.base));
        let address_changed = if retains_addresses {
            let left_address = state.register_pointer_address(left);
            let right_address = state.register_pointer_address(right);
            state
                .terms
                .add_address_equality(left_address, right_address)
        } else {
            false
        };
        let offset_changed =
            left.base == right.base && state.terms.add_equality(&left.offset, &right.offset);
        let pointer_changed = state.close(vec![(left.clone(), right.clone())]);
        if EqualityGraphState::is_storage_block(&left.base)
            || EqualityGraphState::is_storage_block(&right.base)
        {
            let left_address = state.register_pointer_address(left);
            let right_address = state.register_pointer_address(right);
            state
                .terms
                .add_address_equality(left_address, right_address);
        }
        let changed = address_changed || offset_changed || pointer_changed;
        // A query can register both addresses before this equality is
        // stated. Record the input even if their definitions already imply
        // it. The newly stated spelling can carry bounds on its index.
        if changed || retains_addresses {
            state.remember_input(inputs::Input::Address(left.clone(), right.clone()));
        }
        changed
    }
}

/// Pointer-specific compatibility queries for consumers not yet indexed by
/// equality. These enumerate spellings separately from `are_equal`.
impl EqualityGraph {
    pub(in crate::kernel) fn pointer_is_classed(&self, block: &AddressBase) -> bool {
        let mut state = self.state.lock().expect("equality graph");
        state.register_blocks([block.clone()]);
        state.parent.contains_key(block) || state.members.contains_key(block)
    }

    /// A class with exactly two blocks can supply the other written
    /// coordinate directly. Never walk a larger class to find a spelling.
    pub(in crate::kernel) fn sole_affine_member(
        &self,
        representative: &AddressBase,
    ) -> Option<AddressBase> {
        let state = self.state.lock().expect("equality graph");
        let members = state.members.get(representative)?;
        if members.len() != 1 {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        Some(members.iter().next()?.0.clone())
    }

    /// The blocks of `block`'s affine class, itself included: the blocks
    /// `pointer_in_block` can move a pointer of this block into. Charged one
    /// unit per member.
    pub(in crate::kernel) fn pointer_class_blocks(&self, block: &AddressBase) -> Vec<AddressBase> {
        let mut state = self.state.lock().expect("equality graph");
        state.register_blocks([block.clone()]);
        let (representative, _) = state.find(block);
        let mut blocks = vec![representative.clone()];
        if let Some(members) = state.members.get(&representative) {
            for (member, _) in members {
                crate::instrumentation::record_deterministic_work(1);
                blocks.push(member.clone());
            }
        }
        blocks
    }

    /// Transitional resource consumers still enumerate spellings. This is
    /// deliberately separate from congruence lookup, which never enumerates.
    fn pointer_class_members(&self, block: &AddressBase) -> Vec<(AddressBase, AffineOffset)> {
        let mut state = self.state.lock().expect("equality graph");
        state.register_blocks([block.clone()]);
        let (representative, own) = state.find(block);
        let mut blocks = Vec::new();
        let mut push = |member: &AddressBase, delta: &AffineOffset| {
            if let Some(delta) = own.checked_sub(delta) {
                blocks.push((member.clone(), delta));
            }
        };
        push(&representative, &AffineOffset::default());
        if let Some(members) = state.members.get(&representative) {
            for (member, delta) in members {
                push(member, delta);
            }
        }
        blocks
    }

    /// The local scalar storage blocks among a pointer's alias spellings.
    /// Seek the concrete `local:` key interval instead of enumerating opaque
    /// pointer loads in the same class. Offset representability is checked
    /// exactly as in `pointer_spellings`; this only selects blocks to refresh.
    pub(in crate::kernel) fn local_slot_alias_blocks(&self, pointer: &Address) -> Vec<AddressBase> {
        let Some(offset) = AffineOffset::of(&pointer.offset) else {
            return Vec::new();
        };
        let mut state = self.state.lock().expect("equality graph");
        state.register_blocks([pointer.base.clone()]);
        let (representative, own) = state.find(&pointer.base);
        let mut blocks = Vec::new();
        let mut push = |member: &AddressBase, delta: &AffineOffset| {
            if member != &pointer.base
                && member.is_local_block()
                && own
                    .checked_sub(delta)
                    .and_then(|delta| offset.checked_add(&delta))
                    .and_then(|offset| offset.to_offset_term())
                    .is_some()
            {
                blocks.push(member.clone());
            }
        };
        push(&representative, &AffineOffset::default());
        if let Some(members) = state.members.get(&representative) {
            let first = AddressBase::Concrete("local:".into());
            let mut next = members
                .get(&first)
                .map(|value| (&first, value))
                .or_else(|| members.get_greater_than(&first));
            while let Some((member, delta)) = next {
                if !member.is_local_block() {
                    break;
                }
                push(member, delta);
                next = members.get_greater_than(member);
            }
            // Seek the AutomaticLocal interval immediately after Temporary,
            // without visiting
            // unrelated opaque pointer members of the same equality class.
            let mut next = members.get_greater_than(&AddressBase::Temporary(u64::MAX));
            while let Some((
                member
                @ (AddressBase::AutomaticLocal { .. } | AddressBase::ReferenceCarrier { .. }),
                delta,
            )) = next
            {
                push(member, delta);
                next = members.get_greater_than(member);
            }
        }
        blocks
    }

    pub(in crate::kernel) fn pointer_spellings(&self, pointer: &Address) -> Vec<Address> {
        if !self.pointer_is_classed(&pointer.base) {
            return Vec::new();
        }
        let Some(offset) = AffineOffset::of(&pointer.offset) else {
            return Vec::new();
        };
        self.pointer_class_members(&pointer.base)
            .into_iter()
            .filter(|(member, _)| member != &pointer.base)
            .filter_map(|(member, delta)| {
                Some(Address::new(
                    member,
                    offset.checked_add(&delta)?.to_offset_term()?,
                ))
            })
            .collect()
    }
}

impl EqualityGraphState {
    /// The offset among the caller's pointers that `at` is known to be.
    fn outside_place(&self, at: &CanonicalPointer) -> Option<AddressOffset> {
        let (outside, delta) = self.find(&AddressBase::ExternalArgument);
        (at.representative == outside)
            .then(|| at.offset.checked_sub(&delta))??
            .to_offset_term()
    }

    /// Whether `filed` stays where `base` would be filed: a block that may
    /// still be live never replaces a freed one.
    fn keeps_freed(&self, filed: Option<&Address>, base: &Address) -> bool {
        filed.is_some_and(|filed| {
            filed != base
                && self.filed_freed.contains_key(filed)
                && !self.filed_freed.contains_key(base)
        })
    }

    /// File the block at `base` where `name`, a name of its start, lies.
    fn file_freed_block(&mut self, name: &Address, base: &Address) {
        if name.base == AddressBase::ExternalArgument {
            return self.terms.file_freed_place(&name.offset, base);
        }
        let place = self.canonical(name).and_then(|at| self.outside_place(&at));
        if let Some(place) = place {
            self.terms.file_freed_place(&place, base);
        } else {
            let (root, _) = self.find(&name.base);
            let filed = self.freed_anchors.get(&root).map(|(_, base)| base);
            if !self.keeps_freed(filed, base) {
                let anchor = (name.clone(), base.clone());
                self.freed_anchors.insert(root, anchor);
            }
        }
    }

    /// Add the freed blocks that `pointer` is a displacement from, each with
    /// that displacement. A place is a sum of terms, one of which may be the
    /// freed pointer. If none is, each term with a known equal sum is replaced
    /// by it, so neither the order nor the side an equality was written in
    /// matters. The work is the size of the sums, for a fixed number of places.
    fn push_freed_places(&mut self, pointer: &Address, spellings: &mut Vec<Address>) {
        let mut next = AffineOffset::of(&pointer.offset);
        for _ in 0..FREED_PLACES {
            let Some(place) = next.take() else { return };
            let mut parts = vec![place.clone(), place.clone()];
            parts[1].constant = 0;
            parts.extend(place.terms.iter().map(|(atom, coefficient)| {
                let mut term = AffineOffset::default();
                term.terms.insert(atom.clone(), *coefficient);
                term
            }));
            let mut replaced = Some(AffineOffset::constant(place.constant));
            for (index, part) in parts.iter().enumerate() {
                let Some(offset) = part.to_offset_term() else {
                    continue;
                };
                let part_address = pointer.with_offset(offset.clone());
                let id = self.register_pointer_address(&part_address);
                // A C comparison equates the two addresses as numbers. Only a
                // pointer that cannot point into the freed block, such as one
                // past the end of a distinct one, stays usable.
                let numeric = self.terms.numeric_address(&part_address);
                let base = self.terms.freed_address(id).or_else(|| {
                    self.terms
                        .freed_address(numeric)
                        .filter(|base| !base.base.proven_distinct(&pointer.base))
                });
                if let Some(base) = base.cloned() {
                    let rest = place
                        .checked_sub(part)
                        .and_then(|rest| rest.to_offset_term());
                    spellings.extend(rest.map(|rest| {
                        base.with_offset(AddressOffset::raw_add(base.offset.clone(), rest))
                    }));
                    return;
                }
                let sum = self.terms.additive_offset(&offset, false);
                let sum = sum.and_then(|sum| AffineOffset::of(&sum));
                if index == 0 {
                    next = sum;
                } else if index > 1 {
                    replaced =
                        replaced.and_then(|all| all.checked_add(sum.as_ref().unwrap_or(part)));
                }
            }
            // With no term to replace, go on from a sum equal to the whole.
            next = replaced.filter(|sum| *sum != place).or(next);
        }
    }

    fn find(&self, block: &AddressBase) -> (AddressBase, AffineOffset) {
        crate::instrumentation::record_deterministic_work(1);
        self.parent
            .get(block)
            .cloned()
            .unwrap_or_else(|| (block.clone(), AffineOffset::default()))
    }

    fn canonical(&self, pointer: &Address) -> Option<CanonicalPointer> {
        let offset = AffineOffset::of(&pointer.offset)?;
        let (representative, delta) = self.find(&pointer.base);
        Some(CanonicalPointer {
            representative,
            // The representative already uses these coordinates. Move
            // the normalized offset instead of rebuilding its term map.
            offset: if delta.is_constant() && delta.constant == 0 {
                offset
            } else {
                delta.checked_add(&offset)?
            },
        })
    }

    fn weight(&self, block: &AddressBase) -> usize {
        self.weights.get(block).copied().unwrap_or(1)
    }

    fn intern_offset(&mut self, offset: &AffineOffset) -> u64 {
        let mut part = OffsetPart::Constant(offset.constant);
        let mut id = self.intern_offset_part(part);
        for (atom, coefficient) in &offset.terms {
            part = OffsetPart::Term(id, atom.clone(), *coefficient);
            id = self.intern_offset_part(part);
        }
        id
    }

    fn intern_offset_part(&mut self, part: OffsetPart) -> u64 {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(id) = self.offset_parts.get(&part) {
            return *id;
        }
        let id = u64::try_from(self.offset_parts.len()).expect("affine identity capacity");
        self.offset_parts.insert(part, id);
        id
    }

    /// Register the explicit roots and their load-address dependencies once,
    /// with an iterative traversal rather than a semantic nesting limit.
    fn register_blocks(&mut self, roots: impl IntoIterator<Item = AddressBase>) {
        let is_application = |block: &AddressBase| match block {
            AddressBase::Load(_)
            | AddressBase::PureFunctionApplication(_)
            | AddressBase::Match(_) => true,
            AddressBase::Symbolic(variable) | AddressBase::FunctionSymbolic(variable) => {
                crate::kernel::is_load_variable(variable)
            }
            _ => false,
        };
        let mut pending: Vec<_> = roots.into_iter().filter(is_application).collect();
        let mut equalities = Vec::new();
        while let Some(block) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if self.loads.contains_key(&block) || self.registered_applications.contains(&block) {
                continue;
            }
            if matches!(block, AddressBase::Match(_)) {
                // Arm-local addresses are scoped under their constructors.
                // Register only the result. Its binder indexes the scrutinee.
                self.registered_applications =
                    self.registered_applications.with_value(block.clone());
                self.register_pointer_address(&Address::new(block, AddressOffset::constant(0)));
                continue;
            }
            if let AddressBase::PureFunctionApplication(application) = &block {
                // As for a typed read below, only the first registration
                // visits the operands. Keep the mark within this graph.
                self.registered_applications =
                    self.registered_applications.with_value(block.clone());
                for pointer in EqualityGraph::expression_pointer_operands(
                    [],
                    [],
                    [],
                    [application],
                    &mut Default::default(),
                ) {
                    self.register_pointer_address(&pointer);
                    if is_application(&pointer.base) {
                        pending.push(pointer.base.clone());
                    }
                }
                self.register_pointer_address(&Address::new(block, AddressOffset::constant(0)));
                continue;
            }
            let definition = match &block {
                AddressBase::Load(load) => Some((
                    load.point().clone(),
                    load.cell().clone(),
                    crate::kernel::LoadKind::Int32,
                )),
                AddressBase::Symbolic(variable)
                    if crate::kernel::is_load_variable(variable)
                        && crate::kernel::registered_load_bytes_for_variable(variable)
                            == Some(8) =>
                {
                    crate::kernel::eval::registered_load_point_for_variable(variable).and_then(
                        |(point, address)| {
                            crate::kernel::registered_load_kind_for_variable(variable)
                                .map(|kind| (point, address, kind))
                        },
                    )
                }
                _ => None,
            };
            let Some((point, address, kind)) = definition else {
                continue;
            };
            if matches!(
                block,
                AddressBase::Load(_) | AddressBase::FunctionSymbolic(_)
            ) {
                self.registered_applications =
                    self.registered_applications.with_value(block.clone());
                let address_term = self.register_pointer_address(&address);
                let value_term = self.register_pointer_address(&Address::new(
                    block.clone(),
                    AddressOffset::constant(0),
                ));
                self.terms.pointer_read(
                    point.congruence_read_key(),
                    address_term,
                    kind,
                    value_term,
                    block.clone(),
                );
                if is_application(&address.base) {
                    pending.push(address.base.clone());
                }
                continue;
            }
            let memory = point.seen_memory();
            let Some(address_offset) = AffineOffset::of(&address.offset) else {
                continue;
            };
            self.loads.insert(
                block.clone(),
                LoadApplication {
                    memory: memory.read_identity(),
                    address_block: address.base.clone(),
                    address_offset,
                    kind,
                },
            );
            let users = self.uses.get(&address.base).cloned().unwrap_or_default();
            self.uses
                .insert(address.base.clone(), users.with_value(block.clone()));
            let (representative, _) = self.find(&address.base);
            self.weights
                .insert(representative.clone(), self.weight(&representative) + 1);
            self.reindex_load(&block, &mut equalities);
            if is_application(&address.base) {
                pending.push(address.base.clone());
            }
        }
        self.close(equalities);
    }

    fn reindex_load(&mut self, block: &AddressBase, equalities: &mut Vec<(Address, Address)>) {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(old) = self.load_signatures.get(block).cloned() {
            if self.signatures.get(&old) == Some(block) {
                self.signatures.remove(&old);
            }
            self.load_signatures.remove(block);
        }
        let load = self.loads.get(block).expect("registered load").clone();
        let (address_block, delta) = self.find(&load.address_block);
        let Some(offset) = delta.checked_add(&load.address_offset) else {
            return;
        };
        let signature = LoadSignature {
            memory: load.memory,
            address_block,
            address_offset: self.intern_offset(&offset),
            kind: load.kind,
        };
        if let Some(other) = self.signatures.get(&signature) {
            if other != block {
                equalities.push((
                    Address::new(block.clone(), AddressOffset::constant(0)),
                    Address::new(other.clone(), AddressOffset::constant(0)),
                ));
            }
        } else {
            self.signatures.insert(signature.clone(), block.clone());
        }
        self.load_signatures.insert(block.clone(), signature);
    }

    /// Check offset-class equality at a known common affine block base.
    /// This queries selected terms only; no cancellation or class walk runs.
    fn offsets_equal_in_class(
        &mut self,
        left: &Address,
        right: &Address,
        left_delta: &AffineOffset,
        right_delta: &AffineOffset,
    ) -> bool {
        // A congruence merge can equate two loads after each was already
        // bridged to a storage-relative C value. Their blocks then share a
        // representative but carry different symbolic displacements. The
        // exact offset fragment retains that same-class equality.
        if let (Some(left), Some(right)) = (
            AffineOffset::of(&left.offset)
                .and_then(|offset| left_delta.checked_add(&offset))
                .and_then(|offset| offset.to_offset_term()),
            AffineOffset::of(&right.offset)
                .and_then(|offset| right_delta.checked_add(&offset))
                .and_then(|offset| offset.to_offset_term()),
        ) && self.terms.are_equal(&left, &right)
        {
            return true;
        }
        // An exact offset equality can cross blocks only after accounting
        // for their known base displacement. The equal-base case uses the
        // whole offsets directly; a constant displacement can be added to
        // either side. Query both spellings so the answer is symmetric even
        // when only one translated equality was explicitly stated.
        if (left.base == right.base || (left_delta == right_delta && self.terms.has_equivalences()))
            && self.terms.are_equal(&left.offset, &right.offset)
        {
            return true;
        }
        if left.base == right.base
            || !self.terms.has_equivalences()
            || !left_delta.terms.is_empty()
            || !right_delta.terms.is_empty()
        {
            return false;
        }
        let Some(displacement) = left_delta.constant.checked_sub(right_delta.constant) else {
            return false;
        };
        let Ok(displacement) = i64::try_from(displacement) else {
            return false;
        };
        let Some(reverse) = displacement.checked_neg() else {
            return false;
        };
        let shifted_left =
            AddressOffset::raw_add(left.offset.clone(), AddressOffset::constant(displacement));
        let shifted_right =
            AddressOffset::raw_add(right.offset.clone(), AddressOffset::constant(reverse));
        self.terms.are_equal(&shifted_left, &right.offset)
            || self.terms.are_equal(&left.offset, &shifted_right)
    }

    /// Register one address and its affine class coordinate, when spellable.
    /// Exact pointer premises can always refer to the raw address application.
    /// Work is in the selected offset and new parent uses, never class members.
    fn register_pointer_address(&mut self, pointer: &Address) -> u64 {
        let (representative, delta) = self.find(&pointer.base);
        let (raw, new) = self
            .terms
            .address(pointer.base.clone(), pointer.offset.clone());
        if Self::is_storage_block(&pointer.base) {
            self.terms.retain_storage_address(raw, pointer);
        }
        self.terms.retain_additive_address(raw, pointer);
        if new {
            self.weights
                .insert(representative.clone(), self.weight(&representative) + 1);
        }
        if representative != pointer.base
            && let Some(delta) = delta.to_offset_term()
        {
            let translated = AddressOffset::raw_add(pointer.offset.clone(), delta);
            let (canonical, new) = self.terms.address(representative.clone(), translated);
            if new {
                self.weights
                    .insert(representative.clone(), self.weight(&representative) + 1);
            }
            self.terms.add_address_equality(raw, canonical);
        }
        raw
    }

    fn close(&mut self, mut equalities: Vec<(Address, Address)>) -> bool {
        let mut changed = false;
        loop {
            equalities.extend(self.terms.take_pointer_address_merges());
            equalities.extend(self.terms.take_pointer_value_merges().into_iter().map(
                |(left, right)| {
                    (
                        Address::new(left, AddressOffset::constant(0)),
                        Address::new(right, AddressOffset::constant(0)),
                    )
                },
            ));
            let Some((left, right)) = equalities.pop() else {
                break;
            };
            crate::instrumentation::record_deterministic_work(1);
            let (Some(left), Some(right)) = (self.canonical(&left), self.canonical(&right)) else {
                continue;
            };
            if left.representative == right.representative {
                if let (Some(left), Some(right)) =
                    (left.offset.to_offset_term(), right.offset.to_offset_term())
                {
                    changed |= self.terms.add_equality(&left, &right);
                }
                continue;
            }
            let Some(left_from_right) = right.offset.checked_sub(&left.offset) else {
                continue;
            };
            let (moved, kept, delta) =
                if self.weight(&left.representative) <= self.weight(&right.representative) {
                    (left.representative, right.representative, left_from_right)
                } else {
                    let Some(delta) = left_from_right.checked_negate() else {
                        continue;
                    };
                    (right.representative, left.representative, delta)
                };
            changed |= self.relabel(moved, kept, delta, &mut equalities);
        }
        changed
    }

    fn is_storage_block(block: &AddressBase) -> bool {
        matches!(
            block,
            AddressBase::Heap(_)
                | AddressBase::Temporary(_)
                | AddressBase::StringLiteral { .. }
                | AddressBase::StaticObject { .. }
                | AddressBase::AutomaticLocal { .. }
                | AddressBase::ReferenceCarrier { .. }
        ) || matches!(block, AddressBase::Concrete(name) if name != "null")
    }

    fn storage_anchor(&self, root: &AddressBase) -> Option<AddressBase> {
        self.storage_anchors
            .get(root)
            .cloned()
            .unwrap_or_else(|| Self::is_storage_block(root).then(|| root.clone()))
    }

    fn relabel(
        &mut self,
        moved: AddressBase,
        kept: AddressBase,
        moved_from_kept: AffineOffset,
        equalities: &mut Vec<(Address, Address)>,
    ) -> bool {
        let anchors = match (self.storage_anchor(&moved), self.storage_anchor(&kept)) {
            (Some(left), Some(right)) if left == right => Some(left),
            (Some(_), Some(_)) => None,
            (left, right) => {
                // An existing None is ambiguous, not an empty anchor set.
                if self
                    .storage_anchors
                    .get(&moved)
                    .is_some_and(Option::is_none)
                    || self.storage_anchors.get(&kept).is_some_and(Option::is_none)
                {
                    None
                } else {
                    left.or(right)
                }
            }
        };
        let mut deltas = vec![(moved.clone(), moved_from_kept.clone())];
        if let Some(members) = self.members.get(&moved) {
            for (member, delta) in members {
                let Some(delta) = delta.checked_add(&moved_from_kept) else {
                    return false;
                };
                deltas.push((member.clone(), delta));
            }
        }
        // Store a summary only for classes containing concrete evidence.
        if anchors.is_some()
            || self.storage_anchors.contains_key(&moved)
            || self.storage_anchors.contains_key(&kept)
            || Self::is_storage_block(&moved)
            || Self::is_storage_block(&kept)
        {
            self.storage_anchors.insert(kept.clone(), anchors);
        }
        self.storage_anchors.remove(&moved);
        let freed = self.freed_anchors.get(&moved).cloned();
        self.freed_anchors.remove(&moved);
        let open = self.open_anchors.get(&moved).cloned();
        self.open_anchors.remove(&moved);
        let outside = self.find(&AddressBase::ExternalArgument).0;
        if outside == moved || outside == kept {
            // The caller's pointers share a class but not one object.
            self.open_anchors.remove(&kept);
        } else if let Some(open) = open
            && !self.open_anchors.contains_key(&kept)
        {
            self.open_anchors.insert(kept.clone(), open);
        }
        if outside == moved || outside == kept {
            self.freed_outside.extend(freed);
            self.freed_outside
                .extend(self.freed_anchors.get(&kept).cloned());
            self.freed_anchors.remove(&kept);
        } else if let Some(freed) = freed {
            let filed = self.freed_anchors.get(&kept).map(|(_, base)| base);
            if !self.keeps_freed(filed, &freed.1) {
                self.freed_anchors.insert(kept.clone(), freed);
            }
        }
        crate::instrumentation::record_deterministic_work(deltas.len());
        let mut kept_members = self.members.get(&kept).cloned().unwrap_or_default();
        self.weights
            .insert(kept.clone(), self.weight(&moved) + self.weight(&kept));
        self.weights.remove(&moved);
        let mut affected = Vec::new();
        for (member, delta) in deltas {
            if let Some(users) = self.uses.get(&member) {
                affected.extend(users.iter().cloned());
            }
            self.parent
                .insert(member.clone(), (kept.clone(), delta.clone()));
            kept_members.insert(member, delta);
        }
        self.members.remove(&moved);
        self.members.insert(kept.clone(), kept_members);
        self.terms
            .merge_coverage_blocks(&moved, &kept, &moved_from_kept);
        self.terms.shift_addresses(&moved, &kept, &moved_from_kept);
        self.merge_history = Some(std::sync::Arc::new(PointerMergeHistory {
            depth: self.merge_history.as_ref().map_or(1, |node| node.depth + 1),
            merge: PointerClassMerge {
                moved,
                kept,
                moved_from_kept,
            },
            parent: self.merge_history.clone(),
        }));
        for load in affected {
            self.reindex_load(&load, equalities);
        }
        true
    }
}

impl EqualityGraph {
    /// A bounded checking reading: consult the root's word class and at most
    /// two levels of selected operands. Registration retains shared prefixes; leaf
    /// witnesses follow class unions and branch cloning, never a fact-set scan.
    /// This constructs a comparison form, not a replacement for the stored term.
    pub(in crate::kernel) fn checking_word32_root(
        &self,
        term: &crate::kernel::KernelTerm,
        direct_constant: impl Fn(&crate::kernel::KernelTerm) -> Option<u32>,
    ) -> crate::kernel::KernelTerm {
        use crate::kernel::{KernelTerm, KernelTermNode, KernelType};
        use terms::constants::ScalarLeaf;
        let mut state = self.state.lock().expect("equality graph");
        if !state.has_scalar_inputs {
            // Without scalar equalities in the graph, avoid interning query
            // expressions (and firing cast/operator distribution rules) just
            // to check for a class witness. Handle direct syntactic root-local
            // identities, two-level cancellations, and direct child constants
            // directly.
            let result_ty = MachineIntegerType::from_program_type(match term.ty() {
                KernelType::Program(ty) => *ty,
                _ => return term.clone(),
            });
            let literal = |bits: u32| {
                result_ty
                    .filter(|ty| ty.bits() == 32)
                    .map(|ty| KernelTerm::int32_literal(bits).with_machine_observation_type(ty))
                    .unwrap_or_else(|| term.clone())
            };
            let child_const = |child: &KernelTerm| {
                MachineOperandView::Shared(child)
                    .word32_constant()
                    .or_else(|| direct_constant(child))
            };
            if let KernelTermNode::MachineUnary {
                format,
                operator: crate::kernel::MachineUnaryOp::BitwiseNot,
                operand,
            } = term.node()
                && format.bits() == 32
                && let Some(bits) = child_const(operand)
            {
                return literal(!bits);
            }
            let KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            } = term.node()
            else {
                return term.clone();
            };
            if format.bits() != 32 {
                return term.clone();
            }
            use crate::kernel::MachineBinaryOp as Op;
            let [left, right] = arguments;
            let a = child_const(left);
            let b = child_const(right);
            if let (Some(a), Some(b)) = (a, b)
                && let Some(value) = operator.evaluate_word32(*format, a, b)
            {
                return literal(value);
            }
            let identity = match operator {
                Op::Add if a == Some(0) => Some(right),
                Op::Add | Op::Subtract if b == Some(0) => Some(left),
                Op::Multiply if a == Some(1) => Some(right),
                Op::Multiply | Op::Divide if b == Some(1) => Some(left),
                Op::BitwiseAnd if a == Some(u32::MAX) => Some(right),
                Op::BitwiseAnd if b == Some(u32::MAX) => Some(left),
                Op::BitwiseOr | Op::BitwiseXor if a == Some(0) => Some(right),
                Op::BitwiseOr | Op::BitwiseXor | Op::ShiftRight if b == Some(0) => Some(left),
                Op::BitwiseAnd | Op::BitwiseOr if left == right => Some(left),
                _ => None,
            };
            if let Some(other) = identity {
                return other.clone();
            }
            let folded = match operator {
                Op::Subtract | Op::BitwiseXor if left == right => Some(0),
                Op::Multiply | Op::BitwiseAnd if a == Some(0) || b == Some(0) => Some(0),
                Op::BitwiseOr if a == Some(u32::MAX) || b == Some(u32::MAX) => Some(u32::MAX),
                _ => None,
            };
            if let Some(value) = folded {
                return literal(value);
            }
            let syntactic_cancellation = |inner: &KernelTerm, other: &KernelTerm| {
                let KernelTermNode::MachineBinary {
                    format,
                    operator: inner_op,
                    arguments: pair,
                } = inner.node()
                else {
                    return None;
                };
                if format.bits() != 32 {
                    return None;
                }
                match (*operator, *inner_op) {
                    (Op::Add, Op::Subtract) if &pair[1] == other => Some(pair[0].clone()),
                    (Op::Subtract, Op::Add) | (Op::BitwiseXor, Op::BitwiseXor) => {
                        if &pair[0] == other {
                            Some(pair[1].clone())
                        } else if &pair[1] == other {
                            Some(pair[0].clone())
                        } else {
                            None
                        }
                    }
                    _ => None,
                }
            };
            if let Some(cancelled) = syntactic_cancellation(left, right).or_else(|| {
                matches!(operator, Op::Add | Op::BitwiseXor)
                    .then(|| syntactic_cancellation(right, left))
                    .flatten()
            }) {
                return cancelled;
            }
            let updated = arguments.each_ref().map(|child| {
                let Some(ty) = MachineIntegerType::from_program_type(match child.ty() {
                    KernelType::Program(ty) => *ty,
                    _ => return child.clone(),
                }) else {
                    return child.clone();
                };
                if ty.bits() == 32
                    && let Some(bits) = direct_constant(child)
                {
                    return KernelTerm::int32_literal(bits).with_machine_observation_type(ty);
                }
                child.clone()
            });
            if &updated == arguments {
                return term.clone();
            }
            let result = result_ty.expect("machine operand");
            return KernelTerm::machine_binary_shared_as(result, *format, *operator, updated);
        }
        let node = state.terms.shared_int32_class(term);
        state.close(Vec::new());
        let leaf = |state: &mut EqualityGraphState,
                    term: &crate::kernel::KernelTerm,
                    child: bool| {
            let ty = MachineIntegerType::from_program_type(match term.ty() {
                crate::kernel::KernelType::Program(ty) => *ty,
                _ => return None,
            })?;
            if ty.bits() != 32 {
                return None;
            }
            let node = state.terms.shared_int32_class(term);
            state.close(Vec::new());
            match state.terms.scalar_leaf_of_class(node)? {
                ScalarLeaf::Constant(bits) => {
                    // A class constant can replace a child only under the
                    // written equality policy of the checking simplifier.
                    if child
                        && MachineOperandView::Shared(term).word32_constant() != Some(bits)
                        && direct_constant(term) != Some(bits)
                    {
                        return None;
                    }
                    Some(KernelTerm::int32_literal(bits).with_machine_observation_type(ty))
                }
                ScalarLeaf::Variable(variable)
                    if crate::kernel::registered_load_kind_for_variable(&variable).is_some() =>
                {
                    crate::kernel::eval::registered_scalar_read_term(&variable, ty)
                }
                ScalarLeaf::Variable(variable) => Some(KernelTerm::variable(
                    KernelType::Program(ty.program_type()),
                    variable,
                )),
            }
        };
        if state.terms.scalar_leaf_of_class(node).is_some() {
            return leaf(&mut state, term, false).unwrap_or_else(|| term.clone());
        }
        let KernelTermNode::MachineBinary {
            format,
            operator,
            arguments,
        } = term.node()
        else {
            return term.clone();
        };
        if format.bits() != 32 {
            return term.clone();
        }
        // Read the written child operation, not the representative of its
        // equality class: which term was queried first must not select whether
        // a two-level cancellation is available.
        use crate::kernel::MachineBinaryOp as Op;
        let same = |state: &mut EqualityGraphState,
                    a: &crate::kernel::KernelTerm,
                    b: &crate::kernel::KernelTerm| {
            let a = state.terms.shared_int32_class(a);
            let b = state.terms.shared_int32_class(b);
            state.close(Vec::new());
            state.terms.scalar_class_root(a) == state.terms.scalar_class_root(b)
        };
        let cancellation = |state: &mut EqualityGraphState,
                            inner: &crate::kernel::KernelTerm,
                            other: &crate::kernel::KernelTerm| {
            let KernelTermNode::MachineBinary {
                format,
                operator: inner_op,
                arguments: pair,
            } = inner.node()
            else {
                return None;
            };
            if format.bits() != 32 {
                return None;
            }
            match (*operator, *inner_op) {
                (Op::Add, Op::Subtract) if same(state, &pair[1], other) => Some(pair[0].clone()),
                (Op::Subtract, Op::Add) | (Op::BitwiseXor, Op::BitwiseXor) => {
                    if same(state, &pair[0], other) {
                        Some(pair[1].clone())
                    } else if same(state, &pair[1], other) {
                        Some(pair[0].clone())
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };
        let cancelled = cancellation(&mut state, &arguments[0], &arguments[1]).or_else(|| {
            matches!(operator, Op::Add | Op::BitwiseXor)
                .then(|| cancellation(&mut state, &arguments[1], &arguments[0]))
                .flatten()
        });
        if let Some(cancelled) = cancelled {
            state.terms.add_shared_word_identity(term, &cancelled);
            state.close(Vec::new());
            return leaf(&mut state, &cancelled, false).unwrap_or(cancelled);
        }
        let updated = arguments
            .each_ref()
            .map(|child| leaf(&mut state, child, true).unwrap_or_else(|| child.clone()));
        if &updated == arguments {
            return term.clone();
        }
        let result = MachineIntegerType::from_program_type(match term.ty() {
            crate::kernel::KernelType::Program(ty) => *ty,
            _ => return term.clone(),
        })
        .expect("machine operand");
        crate::kernel::KernelTerm::machine_binary_shared_as(result, *format, *operator, updated)
    }

    pub(in crate::kernel) fn scalar_normalization_class_view(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<(u64, crate::kernel::assumptions::SignedConstantResolution)> {
        let [root] = selected_graph_operands(MachineIntegerType::Int32, [term]);
        let mut state = self.state.lock().expect("equality graph");
        let node = if let Some(existing) = state
            .terms
            .existing_scalar_atom(MachineOperandView::Shared(&root))
        {
            existing?
        } else {
            let node = state.terms.shared_int32_class(&root);
            state.close(Vec::new());
            node
        };
        Some((
            state.terms.scalar_class_root(node),
            state.terms.scalar_constant_of_class(node),
        ))
    }

    pub(in crate::kernel) fn scalar_conditional_members(&self, id: u64) -> Vec<MachineAtom> {
        self.state
            .lock()
            .expect("equality graph")
            .terms
            .scalar_conditional_members(id)
    }
}

fn same_graph_operand([left, right]: [MachineOperandView<'_>; 2]) -> bool {
    match (left, right) {
        (MachineOperandView::Shared(a), MachineOperandView::Shared(b)) => a == b,
    }
}

pub(super) fn graph_word_read_parts(
    width: crate::kernel::CarrierWidth,
    operand: MachineOperandView<'_>,
) -> Option<(&ProgramPoint, &Address, LoadKind)> {
    use crate::kernel::CarrierWidth as W;
    let (point, address, kind) = operand.written_read_parts()?;
    ((width == W::Bits32 && kind.is_word32())
        || (width == W::Bits64
            && LoadKind::of_type(crate::kernel::ProgramType::UInt64) == Some(kind)))
    .then_some((point, address, kind))
}

/// A bare cell read in a graph input has a scalar version even when its
/// surface expression names an exact point. Only the remaining load kinds
/// need general canonicalization.
enum GraphRead {
    Current,
    Selected(crate::kernel::WrittenMachineRead),
    Canonical,
}

fn select_graph_read(point: &ProgramPoint, address: &Address, kind: LoadKind) -> GraphRead {
    if point.is_exact_read() {
        let cell = crate::kernel::eval::comparison_cell_of_exact_read(point, address, kind);
        return GraphRead::Selected(cell.written_read(kind));
    }
    if point.read_version_id().is_some()
        || crate::kernel::eval::is_selected_scalar_read(point, address, kind)
    {
        return GraphRead::Current;
    }
    if matches!(
        kind,
        LoadKind::Int8 | LoadKind::UInt8 | LoadKind::Int16 | LoadKind::UInt16 | LoadKind::Bits64
    ) || kind.is_word32()
    {
        return GraphRead::Selected(crate::kernel::canonical_read_at(point, address, kind));
    }
    GraphRead::Canonical
}

/// Select a graph input before taking the graph lock. A read is a
/// coordinate of its own state, even when the cell holds a known value.
fn selected_graph_input(format: MachineIntegerType, operand: MachineOperandView<'_>) -> KernelTerm {
    use crate::kernel::{KernelTermImport, WrittenWordSlot};
    let read = match operand {
        MachineOperandView::Shared(root)
            if let Some(WrittenWordSlot::Read(read, _)) = root.node().written_word_slot() =>
        {
            Some(read)
        }
        _ => None,
    };
    if let Some(input) = read {
        let (point, address, kind) = input.written_read_parts();
        let read = match select_graph_read(point, address, kind) {
            GraphRead::Current => input.clone(),
            GraphRead::Selected(read) => read,
            GraphRead::Canonical => {
                let root = KernelTerm::from_written_word_slot(
                    format,
                    WrittenWordSlot::Read(input.clone(), Default::default()),
                );
                return crate::kernel::eval::canonical_root(&root);
            }
        };
        return KernelTerm::from_owned_machine_read(format, read);
    }
    // Scalar constant lookup also probes addresses and floating operations.
    // The width of the index is independent of these opaque producers.
    if let Some(address) = operand.written_integer_address() {
        let (_, class) = operand.integer_address_parts().expect("numeric address");
        return KernelTerm::numeric_address_term(
            MachineIntegerType::UInt64,
            address,
            crate::kernel::AddressObjectClass::new(class.cloned()),
        );
    }
    let mut import = KernelTermImport::for_exact_field_inputs();
    let root = match operand {
        MachineOperandView::Shared(root) => import.open_machine_input(format, root),
    };
    if root.plain_word_depth().is_some() || operand.float_operation().is_some() {
        return root;
    }
    crate::kernel::memory_history::select_stored_integer_expression(&root)
}

fn retained_comparison_read(root: &KernelTerm) -> Option<KernelTerm> {
    let (point, address, kind) = MachineOperandView::Shared(root).written_read_parts()?;
    let format = kind.written_integer_format()?;
    // The indexed version already identifies the cell. Query it directly
    // without materializing another named read or registering another load.
    if point.is_exact_read()
        && let Some(version) =
            crate::kernel::eval::indexed_comparison_read_point(point, address, kind)
    {
        return KernelTerm::scalar_read_descriptor(format, &version, address, kind);
    }
    Some(match select_graph_read(point, address, kind) {
        GraphRead::Current => root.clone(),
        GraphRead::Selected(read) => KernelTerm::from_owned_machine_read(format, read),
        GraphRead::Canonical => crate::kernel::eval::canonical_root(root),
    })
}

/// Admission and queries select the same read without substituting a stored value.
/// A compound with generic slots also needs its original syntax for a cited input.
fn selected_graph_operand(
    format: MachineIntegerType,
    operand: MachineOperandView<'_>,
    cited: &mut Option<KernelTerm>,
) -> KernelTerm {
    let MachineOperandView::Shared(root) = operand;
    if !root.is_shared_machine_operand() {
        if let crate::kernel::KernelTermNode::ImportedScalar(input) = root.node()
            && MachineIntegerType::from_program_type(input.carrier()).is_some()
        {
            return selected_graph_input(format, operand);
        }
        *cited = Some(root.clone());
        return machine_inputs::graph_root(root, |carrier, input| {
            selected_graph_input(carrier, MachineOperandView::Shared(input))
        });
    }
    if let Some(read) = retained_comparison_read(root) {
        return read.with_machine_observation_type(format);
    }
    if let Some(read) = operand
        .variable()
        .and_then(crate::kernel::eval::registered_load_read_for_variable)
    {
        return KernelTerm::from_owned_machine_read(format, read);
    }
    root.clone()
}

/// Selection can consult memory and its graph. Finish it before taking the graph lock.
fn selected_graph_operands<const N: usize>(
    format: MachineIntegerType,
    operands: [MachineOperandView<'_>; N],
) -> [KernelTerm; N] {
    operands.map(|operand| selected_graph_operand(format, operand, &mut None))
}

#[test]
fn retained_indexed_word_queries_share_native_graph_classes_cold() {
    use crate::kernel::{KernelMemoryRead, KernelTermExport, MachineIntegerType as T};

    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::SymbolicMemory::new();
    let point = ProgramPoint::starting_at(&memory).for_indexed_cell_read();
    let cell = Address::symbolic(Variable(896_432));
    let sibling = Address::symbolic(Variable(896_433));
    let graph = EqualityGraph::default();
    for (format, kind) in [
        (T::Int32, LoadKind::Int32),
        (
            T::UInt64,
            LoadKind::of_type(crate::kernel::ProgramType::UInt64).unwrap(),
        ),
    ] {
        let native = KernelTerm::from_owned_machine_read(
            format,
            KernelMemoryRead::at(point.clone(), &cell).written_read(kind),
        );
        let read = KernelMemoryRead::at(point.clone(), &cell).scalar_operand(format, kind);
        let other = KernelMemoryRead::at(point.clone(), &sibling).scalar_operand(format, kind);
        let knows = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
            if format == T::Int32 {
                graph.are_int32_equal(left, right)
            } else {
                graph.are_uint64_equal(left, right)
            }
        };
        let exports = KernelTermExport::machine_export_count();
        assert!(knows((&native).into(), MachineOperandView::Shared(&read)));
        assert!(
            crate::kernel::reasoning::machine_values_equal_for_memory_resolution(
                format,
                (&native).into(),
                MachineOperandView::Shared(&read),
                &crate::kernel::PureFactContext::new(),
            )
        );
        assert!(!knows(
            MachineOperandView::Shared(&read),
            MachineOperandView::Shared(&other)
        ));
        assert!(!read.has_cached_machine_leaf());
        assert!(!other.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn retained_exact_word_queries_follow_indexed_stores_cold() {
    use crate::kernel::{
        ExecutionState, KernelMemoryRead, KernelTermExport, MachineIntegerType as T,
    };

    let _session = crate::kernel::VerificationSession::enter();
    for format in [T::Int32, T::UInt64] {
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let cell = crate::kernel::SymbolicMemory::local_pointer("graph-selected-exact-word");
        let bytes = kind.byte_width();
        let initial = ExecutionState::new()
            .with_memory(
                crate::kernel::SymbolicMemory::new().with_classed_scalar_block(
                    cell.base.clone(),
                    bytes,
                    format.program_type(),
                    None,
                ),
            )
            .begin_function_entry_memory();
        let stored = |n: u32| {
            if format == T::Int32 {
                crate::kernel::test_terms::int32_literal_value(n)
            } else {
                ProgramValue::uint64_literal(n.into())
            }
        };
        let store = |state: &ExecutionState, n| {
            state
                .clone()
                .with_memory(state.memory().clone().store(cell.clone(), stored(n)))
        };
        let first = store(&initial, 13);
        let second = store(&first, 29);
        let point = first.program_point().for_exact_read();
        let version = point
            .indexed_integer_version(&cell, kind)
            .expect("indexed store");
        let native = KernelTerm::from_owned_machine_read(
            format,
            KernelMemoryRead::at(version, &cell).written_read(kind),
        );
        let make = |point| KernelMemoryRead::at(point, &cell).scalar_operand(format, kind);
        let retained = make(point.clone());
        let overwritten = make(second.program_point().for_exact_read());
        let graph = EqualityGraph::default();
        let equal = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
            if format == T::Int32 {
                graph.are_int32_equal(left, right)
            } else {
                graph.are_uint64_equal(left, right)
            }
        };
        let exports = KernelTermExport::machine_export_count();
        assert!(equal(
            (&native).into(),
            MachineOperandView::Shared(&retained)
        ));
        assert!(
            crate::kernel::reasoning::machine_values_equal_for_memory_resolution(
                format,
                (&native).into(),
                MachineOperandView::Shared(&retained),
                &crate::kernel::PureFactContext::new(),
            )
        );
        assert!(!equal(
            MachineOperandView::Shared(&retained),
            MachineOperandView::Shared(&overwritten),
        ));
        let read = KernelMemoryRead::at(point, &cell).written_read(kind);
        let imported = KernelTerm::owned_imported_scalar(
            format.program_type(),
            crate::kernel::WrittenWordSlot::Read(read, Default::default()),
        );
        assert!(equal((&imported).into(), (&native).into()));
        assert!(!equal((&imported).into(), (&overwritten).into()));
        let Some(crate::kernel::WrittenWordSlot::Read(_, output)) =
            imported.node().written_word_slot()
        else {
            panic!("expected the exact read slot")
        };
        assert!(output.get().is_none());
        assert!(!retained.has_cached_machine_leaf());
        assert!(!overwritten.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointer_domains_distinguish_points_with_equal_memory() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::SymbolicMemory::new();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let read = || {
            let point = crate::kernel::ProgramPoint::starting_at(&memory).for_exact_read();
            Pointer::from_point_read(point, crate::kernel::ProgramType::Int32.ptr(), &cell)
        };
        let left = read();
        let right = read();
        assert_ne!(left.address(), right.address());

        let mut graph = EqualityGraph::default();
        let left_bounds = left.bounds_owner().expect("complete pointer bounds");
        let right_bounds = right.bounds_owner().expect("complete pointer bounds");
        assert!(!graph.provenance_equal(left.provenance(), right.provenance()));
        assert!(!graph.bounds_owners_equal(left_bounds, right_bounds));

        graph.add_pointer_equality(&left, &right);
        assert!(graph.provenance_equal(left.provenance(), right.provenance()));
        assert!(graph.bounds_owners_equal(left_bounds, right_bounds));
    }

    #[test]
    fn pointer_fact_search_uses_admission_order_across_allocations_and_forks() {
        let domain = crate::kernel::Pointer::new(
            Address::symbolic(Variable(985_000)),
            crate::kernel::ProgramType::Int32.ptr(),
        );
        let origin = domain
            .bounds_owner()
            .expect("an unseen pointer has an opaque domain")
            .clone();
        let mut sources = (1..=4)
            .map(|end| {
                std::sync::Arc::new(crate::kernel::ExecutionPureFact::certified(
                    domain
                        .opaque_coverage_fact(&crate::kernel::test_terms::int32_literal_range(
                            at(symbolic(985_100), 0),
                            0,
                            end,
                        ))
                        .expect("coverage names the opaque domain"),
                ))
            })
            .collect::<Vec<_>>();
        // Force admission to oppose allocation-address order, irrespective of
        // the allocator's layout. The old address-keyed index reverses this.
        sources.sort_by_key(|source| std::cmp::Reverse(std::sync::Arc::as_ptr(source) as usize));
        let expected = sources
            .iter()
            .map(|source| source.proposition().clone())
            .collect::<Vec<_>>();
        let graph = EqualityGraph::default();
        graph.admit_pointer_fact(&sources[0]);
        let fork = graph.clone();
        for source in &sources {
            graph.admit_pointer_fact(source);
            graph.admit_pointer_fact(source);
        }
        for source in &sources[2..] {
            fork.admit_pointer_fact(source);
        }
        assert_eq!(graph.subobject_coverage_facts(&origin), expected);
        assert_eq!(
            fork.subobject_coverage_facts(&origin),
            vec![
                expected[0].clone(),
                expected[2].clone(),
                expected[3].clone()
            ]
        );
        assert!(
            EqualityGraph::default()
                .subobject_coverage_facts(&origin)
                .is_empty()
        );
    }

    fn symbolic(id: u64) -> AddressBase {
        AddressBase::Symbolic(Variable(id))
    }

    fn at(block: AddressBase, offset: i64) -> Address {
        Address::new(block, AddressOffset::constant(offset))
    }

    fn index(id: u64) -> crate::kernel::KernelTerm {
        crate::kernel::test_terms::int32_variable(id)
    }

    // Retained zero-displacement spellings may share their base's class.
    // Alignment against an unrelated supplier must not expand that cycle.
    #[test]
    fn additive_spelling_alignment_is_bounded_when_its_base_is_equal() {
        let mut graph = EqualityGraph::default();
        let base = Address::symbolic(Variable(999_101));
        let index = index(999_102);
        let address = base.offset_by_elements(crate::kernel::MachineOperandView::Shared(&index), 4);
        assert!(graph.add_equality(&base, &address));
        let unrelated = Address::symbolic(Variable(999_103));
        assert!(graph.pointer_at_base(&base, &unrelated).is_none());
    }

    // `q = p + 4` places `q + 12` at `p + 16`. A step the graph does not know
    // as a constant is not folded into it.
    #[test]
    fn a_constant_step_from_an_equal_place_is_restated_from_the_base() {
        let external = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                crate::kernel::test_terms::scale_int32_root(index(id), 1),
            )
        };
        let (base, other, unrelated) = (external(999_301), external(999_302), external(999_303));
        let mut graph = EqualityGraph::default();
        assert!(graph.add_offset_equality(&other.offset, &base.offset_by_bytes(4).offset));
        assert_eq!(
            graph.pointer_at_base(&other.offset_by_bytes(12), &base),
            Some(base.offset_by_bytes(16))
        );
        assert_ne!(
            graph.pointer_at_base(&unrelated.offset_by_bytes(12), &base),
            Some(base.offset_by_bytes(16))
        );
        // The other way round, and between two places known from a third.
        assert_eq!(
            graph.pointer_at_base(&base.offset_by_bytes(12), &other),
            Some(other.offset_by_bytes(8))
        );
        let third = external(999_305);
        assert!(graph.add_offset_equality(&third.offset, &base.offset_by_bytes(12).offset));
        assert_eq!(
            graph.pointer_at_base(&third, &other.offset_by_bytes(4)),
            Some(other.offset_by_bytes(8))
        );
        // Equal names, one of them already moved.
        let same = external(999_306);
        assert!(graph.add_offset_equality(&same.offset, &unrelated.offset));
        assert_eq!(
            graph.pointer_at_base(&same.offset_by_bytes(12), &unrelated.offset_by_bytes(8)),
            Some(unrelated.offset_by_bytes(12))
        );
        assert_eq!(graph.constant_distance(&unrelated, &base), None);
        let shifted = other.offset_by_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_304)),
            1,
        );
        assert_eq!(graph.constant_distance(&shifted, &base), None);
    }

    #[test]
    fn wide_borrow_alignment_uses_native_displacement_after_a_mixed_prefix() {
        let mut graph = EqualityGraph::default();
        let bytes = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::scale_int32_root(index(999_400), 1),
        );
        let mixed = bytes
            .offset_by_typed_elements(
                crate::kernel::MachineOperandView::Shared(&index(999_401)),
                1,
                true,
                true,
            )
            .offset_by_elements(
                crate::kernel::MachineOperandView::Shared(&index(999_402)),
                1,
            );
        let wide = bytes.offset_by_typed_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_403)),
            1,
            true,
            true,
        );
        assert!(graph.add_offset_equality(&mixed.offset, &wide.offset));
        assert_eq!(
            graph.pointer_at_base_with_wide_index(&mixed, &bytes),
            Some(wide)
        );
    }

    #[test]
    fn wide_byte_lane_prefers_cursor_producer_at_supplier_base_over_intermediate_alias() {
        let mut graph = EqualityGraph::default();
        let bytes = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::scale_int32_root(index(999_410), 1),
        );
        let entry = Address::symbolic(Variable(999_411));
        let cursor = Address::symbolic(Variable(999_412));
        let entry_from_bytes = bytes.offset_by_typed_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_413)),
            1,
            true,
            true,
        );
        let cursor_from_bytes = bytes.offset_by_typed_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_414)),
            1,
            true,
            true,
        );
        let cursor_from_entry = entry.offset_by_typed_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_415)),
            1,
            true,
            true,
        );
        assert!(graph.add_equality(&entry, &entry_from_bytes));
        assert!(graph.add_equality(&cursor, &cursor_from_bytes));
        assert!(graph.add_equality(&cursor, &cursor_from_entry));
        // An incidental read on the byte lane through the intermediate symbolic
        // base must not shadow the cursor's direct supplier-base coordinate.
        let lane = cursor.offset_by_bytes(1);
        let intermediate_lane = cursor_from_entry.offset_by_bytes(1);
        assert!(graph.add_equality(&lane, &intermediate_lane));
        assert_eq!(
            graph.pointer_at_base_with_wide_index(&lane, &bytes),
            Some(cursor_from_bytes.offset_by_bytes(1))
        );
    }

    #[test]
    fn retained_offset_spelling_does_not_identify_unrelated_address_bases() {
        let mut graph = EqualityGraph::default();
        let base = Address::symbolic(Variable(999_300));
        let bytes = Address::symbolic(Variable(999_301));
        let computed = base.offset_by_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_302)),
            1,
        );
        let wide = bytes.offset_by_typed_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_303)),
            1,
            true,
            true,
        );
        assert!(graph.add_offset_equality(&computed.offset, &wide.offset));
        assert!(!graph.are_equal(&computed, &wide));
        assert!(
            graph
                .pointer_at_base_with_wide_index(&computed, &bytes)
                .is_none()
        );
    }

    #[test]
    fn offsets_spelled_differently_share_one_normal_form() {
        let nested = AddressOffset::raw_add(
            AddressOffset::raw_add(
                crate::kernel::test_terms::scaled_int32_root(index(7), 4),
                AddressOffset::constant(4),
            ),
            AddressOffset::constant(4),
        );
        let flat = AddressOffset::raw_add(
            AddressOffset::constant(8),
            crate::kernel::test_terms::scaled_int32_root(index(7), 4),
        );
        assert_eq!(AffineOffset::of(&nested), AffineOffset::of(&flat));
        let other_index = AddressOffset::raw_add(
            AddressOffset::constant(8),
            crate::kernel::test_terms::scaled_int32_root(index(8), 4),
        );
        assert_ne!(AffineOffset::of(&flat), AffineOffset::of(&other_index));
    }

    #[test]
    fn a_constant_index_folds_with_its_sign() {
        let minus_one = crate::kernel::test_terms::scaled_int32_root(
            crate::kernel::test_terms::int32_literal(u32::MAX),
            8,
        );
        assert_eq!(
            AffineOffset::of(&minus_one),
            Some(AffineOffset::constant(-8))
        );
    }

    #[test]
    fn a_chain_and_a_displacement_are_proved_without_a_walk() {
        let mut classes = EqualityGraph::default();
        assert!(classes.add_equality(&at(symbolic(1), 0), &at(symbolic(2), 0)));
        assert!(classes.add_equality(&at(symbolic(2), 0), &at(symbolic(3), 16)));
        assert!(classes.are_equal(&at(symbolic(1), 0), &at(symbolic(3), 16)));
        assert!(classes.are_equal(&at(symbolic(1), 8), &at(symbolic(3), 24)));
        assert!(!classes.are_equal(&at(symbolic(1), 8), &at(symbolic(3), 8)));
        assert!(!classes.are_equal(&at(symbolic(1), 0), &at(symbolic(4), 0)));
    }

    #[test]
    fn class_merge_deltas_follow_only_the_persistent_branch() {
        let root = EqualityGraph::default();
        assert!(root.pointer_merges_since(&root).unwrap().is_empty());
        let mut left = root.clone();
        let mut right = root.clone();
        assert!(left.add_equality(&at(symbolic(31), 8), &at(symbolic(32), 0)));
        let first = left.clone();
        assert!(left.add_equality(&at(symbolic(32), 0), &at(symbolic(33), 4)));
        let merges = left.pointer_merges_since(&root).unwrap();
        assert_eq!(merges.len(), 2);
        for merge in &merges {
            let displaced = merge
                .moved_from_kept
                .to_offset_term()
                .expect("constant displacement has a pointer spelling");
            assert!(left.are_equal(
                &at(merge.moved.clone(), 0),
                &Address::new(merge.kept.clone(), displaced),
            ));
        }
        assert_eq!(left.pointer_merges_since(&first).unwrap().len(), 1);
        assert!(first.pointer_merges_since(&left).is_none());

        assert!(right.add_equality(&at(symbolic(40), 0), &at(symbolic(41), 0)));
        assert_eq!(right.pointer_merges_since(&root).unwrap().len(), 1);
        assert!(left.pointer_merges_since(&right).is_none());
        assert!(
            EqualityGraph::default()
                .pointer_merges_since(&root)
                .is_none()
        );
    }

    fn at_offset(block: AddressBase, offset: AddressOffset) -> Address {
        Address::new(block, offset)
    }

    #[test]
    fn affine_offset_equality_reaches_same_block_solve() {
        let base = symbolic(11_080);
        let x = AddressOffset::variable(Variable(11_081));
        let nested = AddressOffset::raw_add(
            AddressOffset::raw_add(x.clone(), AddressOffset::constant(4)),
            AddressOffset::constant(4),
        );
        let reordered = AddressOffset::raw_add(AddressOffset::constant(8), x.clone());
        let wrong = AddressOffset::add(x, AddressOffset::constant(9));
        let context = PureFactContext::new();
        assert!(
            context
                .equality_graph
                .are_offsets_equal(&nested.clone(), &reordered.clone())
        );
        assert!(
            context
                .equality_graph
                .are_offsets_equal(&reordered.clone(), &nested.clone())
        );
        assert_eq!(
            context
                .selected_for_test()
                .decide_selected_field(&StoredConditionTerm::address_equal(
                    &at_offset(base.clone(), nested.clone()),
                    &at_offset(base.clone(), reordered.clone())
                )),
            Some(true)
        );
        assert!(
            !context
                .equality_graph
                .are_offsets_equal(&nested.clone(), &wrong)
        );
        assert_ne!(
            context
                .selected_for_test()
                .decide_selected_field(&StoredConditionTerm::address_equal(
                    &at_offset(base.clone(), nested),
                    &at_offset(base, wrong)
                )),
            Some(true)
        );
    }

    #[test]
    fn same_block_pointer_query_uses_exact_offset_classes() {
        let left_offset = AddressOffset::variable(Variable(11_001));
        let right_offset = AddressOffset::variable(Variable(11_002));
        let base = symbolic(11_003);
        let left = at_offset(base.clone(), left_offset.clone());
        let right = at_offset(base.clone(), right_offset.clone());
        let other_block = at_offset(symbolic(11_004), right_offset.clone());
        let trunk = EqualityGraph::default();
        assert!(!trunk.are_equal(&left, &right));
        let mut branch = trunk.clone();
        branch.add_offset_equality(&left_offset.clone(), &right_offset.clone());
        assert!(branch.are_equal(&left, &right));
        assert!(!trunk.are_equal(&left, &right));
        assert!(!branch.are_equal(&left, &other_block));
    }

    #[test]
    fn same_block_pointer_premise_joins_offsets_and_survives_only_in_its_context() {
        let block = symbolic(11_020);
        let x = AddressOffset::variable(Variable(11_021));
        let y = AddressOffset::variable(Variable(11_022));
        let z = AddressOffset::variable(Variable(11_023));
        let left = at_offset(block.clone(), x.clone());
        let middle = at_offset(block, y.clone());
        let pointer_fact = StoredConditionTerm::address_equal(&left.clone(), &middle.clone());
        let offset_fact = StoredConditionTerm::address_offset_equal(&y.clone(), &z.clone());
        let trunk = PureFactContext::new().assume_condition_field(offset_fact.clone(), true);
        let branch = trunk
            .clone()
            .assume_condition_field(pointer_fact.clone(), true);
        assert!(
            !trunk
                .equality_graph
                .are_offsets_equal(&x.clone(), &z.clone())
        );
        assert!(
            branch
                .equality_graph
                .are_offsets_equal(&x.clone(), &z.clone())
        );
        assert!(branch.equality_graph.are_equal(
            &at_offset(
                left.base.clone(),
                AddressOffset::add(x.clone(), AddressOffset::constant(8))
            ),
            &at_offset(
                left.base.clone(),
                AddressOffset::add(z.clone(), AddressOffset::constant(8))
            ),
        ));
        let restricted = branch.restricted_to_stored_facts(&[(offset_fact, true)], &[]);
        assert!(
            !restricted
                .equality_graph
                .are_offsets_equal(&x.clone(), &z.clone())
        );

        let mut cross_block = EqualityGraph::default();
        cross_block.add_equality(&left, &at_offset(symbolic(11_024), y.clone()));
        assert!(!cross_block.are_offsets_equal(&x.clone(), &y.clone()));
    }

    #[test]
    fn equal_base_displacements_transport_exact_offset_edges_across_blocks() {
        let a = symbolic(11_040);
        let b = symbolic(11_041);
        let c = symbolic(11_042);
        let x = AddressOffset::variable(Variable(11_043));
        let y = AddressOffset::variable(Variable(11_044));
        let offset_fact = StoredConditionTerm::address_offset_equal(&x.clone(), &y.clone());
        let ab = StoredConditionTerm::address_equal(&at(a.clone(), 0), &at(b.clone(), 0));
        let bc = StoredConditionTerm::address_equal(&at(b.clone(), 0), &at(c.clone(), 0));
        let trunk = PureFactContext::new().assume_condition_field(offset_fact.clone(), true);
        let branch = trunk
            .clone()
            .assume_condition_field(ab.clone(), true)
            .assume_condition_field(bc.clone(), true);
        let left = at_offset(a.clone(), x.clone());
        let right = at_offset(c.clone(), y.clone());
        assert!(!trunk.equality_graph.are_equal(&left, &right));
        assert!(branch.equality_graph.are_equal(&left, &right));
        let restricted = branch.restricted_to_stored_facts(&[(offset_fact, true)], &[]);
        assert!(!restricted.equality_graph.are_equal(&left, &right));

        let mut displaced = EqualityGraph::default();
        displaced.add_offset_equality(&x.clone(), &y.clone());
        displaced.add_equality(&at(a.clone(), 0), &at(b.clone(), 8));
        assert!(!displaced.are_equal(&at_offset(a, x), &at_offset(b, y)));
    }

    #[test]
    fn constant_displacement_uses_only_a_stated_translated_offset_equality() {
        let a = symbolic(11_060);
        let b = symbolic(11_061);
        let x = AddressOffset::variable(Variable(11_062));
        let y = AddressOffset::variable(Variable(11_063));
        let translated = AddressOffset::add(x.clone(), AddressOffset::constant(8));
        let offset_fact = StoredConditionTerm::address_offset_equal(&translated, &y.clone());
        let pointer_fact = StoredConditionTerm::address_equal(&at(a.clone(), 0), &at(b.clone(), 8));
        let trunk = PureFactContext::new().assume_condition_field(offset_fact.clone(), true);
        let branch = trunk
            .clone()
            .assume_condition_field(pointer_fact.clone(), true);
        let left = at_offset(a.clone(), x.clone());
        let right = at_offset(b.clone(), y.clone());
        assert!(!trunk.equality_graph.are_equal(&left, &right));
        assert!(branch.equality_graph.are_equal(&left, &right));
        assert!(branch.equality_graph.are_equal(&right, &left));
        assert_eq!(
            branch.decide_boolean_operand(
                StoredConditionTerm::address_equal(&left.clone(), &right.clone()).producer_view()
            ),
            Some(true)
        );
        assert!(
            !branch
                .equality_graph
                .are_equal(&left, &at_offset(b.clone(), x.clone()))
        );
        let restricted = branch.restricted_to_stored_facts(&[(offset_fact, true)], &[]);
        assert!(!restricted.equality_graph.are_equal(&left, &right));

        let mut other_spelling = EqualityGraph::default();
        other_spelling.add_equality(&at(a.clone(), 0), &at(b.clone(), 8));
        other_spelling.add_offset_equality(
            &x.clone(),
            &AddressOffset::add(y.clone(), AddressOffset::constant(-8)),
        );
        assert!(other_spelling.are_equal(&left, &right));
        assert!(other_spelling.are_equal(&right, &left));

        let mut unraisable = EqualityGraph::default();
        unraisable.add_equality(&at(a, 0), &at(b, i64::MIN));
        unraisable.add_offset_equality(
            &(AddressOffset::raw_add(x.clone(), AddressOffset::constant(i64::MIN))).clone(),
            &y.clone(),
        );
        // The raw address applications can use the stated MIN translation
        // directly, without constructing its unrepresentable opposite sign.
        assert!(unraisable.are_equal(&left, &right));
        assert!(unraisable.are_equal(&right, &left));
        assert!(!unraisable.are_equal(&left, &right.offset_by_bytes(1)));
    }

    #[test]
    fn mixed_offset_and_block_premises_compose_in_any_order() {
        let x = at_offset(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(930_001)),
        );
        let y = at_offset(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(930_002)),
        );
        let z = at(symbolic(930_003), 0);
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut graph = EqualityGraph::default();
            for premise in order {
                match premise {
                    0 => {
                        graph.add_offset_equality(&x.offset, &y.offset);
                    }
                    1 => {
                        graph.add_equality(&y, &z);
                    }
                    2 => {
                        graph.add_equality(&z, &Address::null());
                    }
                    _ => unreachable!(),
                }
            }
            assert!(graph.are_equal(&x, &Address::null()), "order={order:?}");
            assert!(graph.are_equal(&Address::null(), &x), "order={order:?}");
            assert!(!graph.are_equal(&x, &Address::null().offset_by_bytes(1)));
        }
    }

    #[test]
    fn same_block_pointer_query_uses_scaled_int32_congruence() {
        let base = symbolic(11_010);
        let offset = |id| {
            AddressOffset::add(
                crate::kernel::test_terms::scale_int32_root(index(id), 4),
                AddressOffset::constant(8),
            )
        };
        let left = at_offset(base.clone(), offset(11_011));
        let right = at_offset(base.clone(), offset(11_012));
        let wrong_width = at_offset(
            base.clone(),
            AddressOffset::add(
                crate::kernel::test_terms::scale_int32_root(index(11_012), 8),
                AddressOffset::constant(8),
            ),
        );
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_equal(&left, &right));
        graph.add_int32_equality(&index(11_011), &index(11_012));
        assert!(graph.are_equal(&left, &right));
        assert!(!graph.are_equal(&left, &wrong_width));
        assert!(!graph.are_equal(&left, &at_offset(symbolic(11_013), offset(11_012))));
    }

    #[test]
    fn same_block_pointer_query_does_not_turn_wrapping_index_into_exact_offset() {
        let base = symbolic(11_014);
        let max = crate::kernel::test_terms::int32_literal(i32::MAX as u32);
        let wrapped = at_offset(
            base.clone(),
            crate::kernel::test_terms::scale_int32_root(
                crate::kernel::test_terms::int32_sum(
                    max.clone(),
                    crate::kernel::test_terms::int32_literal(1),
                ),
                4,
            ),
        );
        let exact_sum = at_offset(
            base,
            AddressOffset::add(
                crate::kernel::test_terms::scale_int32_root(max, 4),
                AddressOffset::constant(4),
            ),
        );
        assert!(!EqualityGraph::default().are_equal(&wrapped, &exact_sum));
    }

    #[test]
    fn a_symbolic_displacement_carries_through_the_class() {
        let mut classes = EqualityGraph::default();
        let element = Address::new(
            symbolic(2),
            crate::kernel::test_terms::scaled_int32_root(index(9), 4),
        );
        classes.add_equality(&at(symbolic(1), 0), &element);
        let next = Address::new(
            symbolic(2),
            AddressOffset::raw_add(
                crate::kernel::test_terms::scaled_int32_root(index(9), 4),
                AddressOffset::constant(4),
            ),
        );
        assert!(classes.are_equal(&at(symbolic(1), 4), &next));
        assert!(!classes.are_equal(&at(symbolic(1), 4), &element));
    }

    #[test]
    fn an_equality_inside_one_class_records_its_exact_offset() {
        let mut classes = EqualityGraph::default();
        classes.add_equality(&at(symbolic(1), 0), &at(symbolic(2), 0));
        let indexed = at_offset(
            symbolic(2),
            crate::kernel::test_terms::scale_int32_root(index(91), 4),
        );
        assert!(classes.add_equality(&at(symbolic(1), 0), &indexed));
        assert!(classes.are_equal(&at(symbolic(1), 0), &at(symbolic(2), 0)));
        assert!(classes.are_equal(&at(symbolic(1), 0), &indexed));
        assert!(!classes.are_equal(&at(symbolic(1), 0), &at(symbolic(2), 8)));
    }

    #[test]
    fn pointer_class_members_restate_a_pointer_in_every_member() {
        let mut classes = EqualityGraph::default();
        classes.add_equality(&at(symbolic(1), 0), &at(symbolic(2), 8));
        classes.add_equality(&at(symbolic(3), 4), &at(symbolic(2), 0));
        let blocks = classes.pointer_class_members(&symbolic(1));
        assert_eq!(blocks.len(), 3);
        for (member, delta) in blocks {
            let restated = Address::new(
                member,
                AddressOffset::constant(i64::try_from(delta.constant).expect("small constant")),
            );
            assert!(delta.terms.is_empty());
            assert!(classes.are_equal(&at(symbolic(1), 0), &restated));
        }
    }

    #[test]
    fn pointer_spellings_name_the_same_address_in_each_member() {
        let mut classes = EqualityGraph::default();
        assert!(classes.pointer_spellings(&at(symbolic(1), 4)).is_empty());
        let element = Address::new(
            symbolic(2),
            crate::kernel::test_terms::scaled_int32_root(index(9), 8),
        );
        classes.add_equality(&at(symbolic(1), 0), &element);
        classes.add_equality(&at(symbolic(3), 16), &at(symbolic(1), 0));
        let spellings = classes.pointer_spellings(&at(symbolic(1), 4));
        assert_eq!(spellings.len(), 2);
        for spelling in &spellings {
            assert_ne!(spelling.base, symbolic(1));
            assert!(classes.are_equal(spelling, &at(symbolic(1), 4)));
        }
        assert!(spellings.contains(&at(symbolic(3), 20)));
        assert!(
            classes
                .pointer_spellings(&element)
                .contains(&at(symbolic(1), 0)),
            "inverse symbolic displacements must cancel before a cell-map lookup"
        );
    }

    #[test]
    fn explicit_pointer_load_identity_is_typed_and_congruent() {
        let p = at(symbolic(51_100), 0);
        let q = at(symbolic(51_101), 0);
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(p.base.clone(), 8));
        let later = crate::kernel::intern_memory(
            memory
                .memory()
                .clone()
                .store(p.clone(), crate::kernel::test_terms::int32_literal_value(7)),
        );
        let from_p = Address::loaded_value(&memory, &p);
        let from_p_again = Address::loaded_value(&memory, &p);
        let from_q = Address::loaded_value(&memory, &q);
        let from_later = Address::loaded_value(&later, &p);
        assert_eq!(from_p, from_p_again);
        assert_ne!(from_p, from_q);
        assert_ne!(from_p, from_later);
        let definition = from_p.as_loaded_value().unwrap();
        assert_eq!(
            definition.identity,
            from_p_again.as_loaded_value().unwrap().identity
        );
        assert_eq!(definition.defining_address, p);
        assert_eq!(definition.point.seen_memory().arena_id(), memory.arena_id());
        let byte_view = Pointer::new(from_p.clone(), ProgramType::Int32.ptr())
            .with_type(ProgramType::UInt8.ptr());
        assert_eq!(byte_view.address(), &from_p);
        let displaced = from_p.offset_by_bytes(8);
        assert_eq!(
            displaced.as_loaded_value().unwrap().displacement,
            AddressOffset::constant(8)
        );
        assert!(from_p.has_symbolic_block());
        let cell_bits = crate::kernel::test_terms::int32_read(ProgramPoint::at(&memory), p.clone());
        // A pointer read of the cell names the typed read, whatever the
        // pointee width; an address indexed by the cell's scalar does not.
        let named_read =
            Address::loaded_from_operand(crate::kernel::MachineOperandView::Shared(&cell_bits))
                .unwrap();
        assert_eq!(
            Address::loaded_from_operand(crate::kernel::MachineOperandView::Shared(&cell_bits))
                .unwrap(),
            named_read
        );
        let read = named_read.as_loaded_value().expect("a typed pointer read");
        assert_eq!(read.defining_address, p);
        assert_eq!(read.displacement, AddressOffset::constant(0));
        let scalar_indexed_address =
            p.offset_by_elements(crate::kernel::MachineOperandView::Shared(&cell_bits), 8);
        assert!(scalar_indexed_address.as_loaded_value().is_none());
        assert_ne!(scalar_indexed_address, named_read);
        assert_ne!(scalar_indexed_address, from_p);
        let ProgramValue::Pointer(execution_value) = memory
            .memory()
            .symbolic_pointer_load_here(&p, ProgramType::Int64.ptr())
        else {
            panic!("pointer-typed load must produce a pointer value");
        };
        assert_eq!(execution_value.address(), &named_read);

        // A scalar read of the same cell may have a four-byte interpretation;
        // it cannot determine whether the distinct pointer-load name enters
        // the graph's eight-byte application index.
        crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &p,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_pointer_loads_equal(&memory, &p, &q));
        assert!(!graph.are_equal(&from_p, &from_q));
        graph.add_equality(&p, &q);
        assert!(graph.are_pointer_loads_equal(&memory, &p, &q));
        assert!(graph.are_equal(&from_p, &from_q));
        assert!(graph.are_equal(&displaced, &from_q.offset_by_bytes(8)));
        assert!(!graph.are_equal(&from_p, &from_later));
    }

    #[test]
    fn explicit_pointer_load_congruence_is_branch_local_and_order_independent() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let p = at(symbolic(51_201), 0);
        let q = at(symbolic(51_202), 0);
        let left = Address::loaded_value(&memory, &p);
        let right = Address::loaded_value(&memory, &q);
        let x = at(symbolic(51_203), 0);
        let y = at(symbolic(51_204), 0);
        for address_first in [false, true] {
            let mut trunk = EqualityGraph::default();
            trunk.add_equality(&left, &x);
            trunk.add_equality(&right, &y);
            let sibling = trunk.clone();
            let mut branch = trunk.clone();
            if address_first {
                branch.add_equality(&p, &q);
            }
            assert!(!sibling.are_pointer_loads_equal(&memory, &p, &q));
            assert!(!sibling.are_equal(&x, &y));
            assert!(!trunk.are_equal(&x, &y));
            if !address_first {
                assert!(!branch.are_pointer_loads_equal(&memory, &p, &q));
                assert!(!branch.are_equal(&x, &y));
                branch.add_equality(&p, &q);
            }
            assert!(branch.are_pointer_loads_equal(&memory, &p, &q));
            assert!(branch.are_equal(&x, &y));
            assert!(branch.are_equal(&left.offset_by_bytes(8), &right.offset_by_bytes(8)));
            assert!(!trunk.are_equal(&left, &right));
        }
    }

    // Whole-offset equality is not an affine block merge. All read consumers
    // must nevertheless see it, including when learned after registration.
    #[test]
    fn typed_reads_follow_whole_address_congruence() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let p = at_offset(
            symbolic(910_001),
            crate::kernel::test_terms::scale_int32_root(index(910_002), 8),
        );
        let q = at_offset(
            symbolic(910_001),
            crate::kernel::test_terms::scale_int32_root(index(910_003), 8),
        );
        let left = Address::loaded_value(&memory, &p);
        let right = Address::loaded_value(&memory, &q);
        for early in [false, true] {
            let mut graph = EqualityGraph::default();
            let sibling = graph.clone();
            if !early {
                assert!(!graph.are_equal(&left, &right));
            }
            graph.add_offset_equality(&p.offset, &q.offset);
            assert!(graph.are_equal(&p, &q));
            assert!(graph.are_equal(&left, &right));
            assert!(!sibling.are_equal(&left, &right));
            assert!(!graph.are_equal(
                &left,
                &Address::loaded_value(&memory, &q.offset_by_bytes(8))
            ));
            let changed = crate::kernel::intern_memory(
                memory
                    .memory()
                    .clone()
                    .store(p.clone(), crate::kernel::test_terms::int32_literal_value(7)),
            );
            assert!(!graph.are_equal(&left, &Address::loaded_value(&changed, &q)));
        }
    }

    #[test]
    fn loads_at_equal_pointers_of_one_state_are_one_value() {
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block(symbolic(51), 16),
        );
        // A later state where the cell `p` addresses was written.
        let other_memory = crate::kernel::intern_memory(memory.memory().clone().store(
            at(symbolic(41), 0),
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        let name = |memory: &crate::kernel::SharedMemory, address: Address| {
            AddressBase::Symbolic(crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at((memory).memory()),
                &address,
                crate::kernel::LoadKind::Int32,
                8,
                &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            ))
        };
        let through_p = name(&memory, at(symbolic(41), 0));
        let through_q = name(&memory, at(symbolic(42), 0));
        let through_p_later = name(&other_memory, at(symbolic(41), 0));
        let through_r = name(&memory, at(symbolic(43), 0));
        let mut classes = EqualityGraph::default();
        assert!(!classes.are_equal(&at(through_p.clone(), 8), &at(through_q.clone(), 8)));
        classes.add_equality(&at(symbolic(41), 0), &at(symbolic(42), 0));
        assert!(classes.are_equal(&at(through_p.clone(), 8), &at(through_q.clone(), 8)));
        assert!(!classes.are_equal(&at(through_p.clone(), 8), &at(through_q, 0)));
        assert!(!classes.are_equal(&at(through_p.clone(), 8), &at(through_p_later, 8)));
        assert!(!classes.are_equal(&at(through_p.clone(), 8), &at(through_r.clone(), 8)));
        // A loaded pointer an equality puts in a class brings the loads
        // congruent to it along.
        classes.add_equality(&at(through_r.clone(), 0), &at(symbolic(60), 0));
        let through_r_again = name(&memory, at(symbolic(43), 0));
        assert!(classes.are_equal(&at(through_r_again, 4), &at(symbolic(60), 4)));
    }

    #[test]
    fn congruent_loads_merge_their_existing_explicit_classes() {
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block(symbolic(101), 16),
        );
        let p = at(symbolic(102), 0);
        let q = at(symbolic(103), 0);
        let load = |address: &Address| {
            at(
                AddressBase::Symbolic(crate::kernel::load_variable_for_cell_with_origin(
                    &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                    address,
                    crate::kernel::LoadKind::Int32,
                    8,
                    &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                )),
                0,
            )
        };
        let lp = load(&p);
        let lq = load(&q);
        let x = at(symbolic(104), 0);
        let y = at(symbolic(105), 0);
        let mut classes = EqualityGraph::default();
        classes.add_equality(&p, &q);
        assert!(classes.are_equal(&lp, &lq));
        classes.add_equality(&lp, &x);
        classes.add_equality(&lq, &y);
        assert!(classes.are_equal(&lp, &lq));
        assert!(classes.are_equal(&x, &y));
    }

    #[test]
    fn cross_state_load_equality_requires_a_supplied_conclusion() {
        // The store goes through a pointer structure cannot separate from the
        // cell; only a stated disequality does. The two reads therefore get
        // different names, and only the path's facts make them one value.
        let cell = Address::new(AddressBase::Heap(95_001), AddressOffset::constant(0));
        let other = at(symbolic(95_003), 0);
        let before = crate::kernel::SymbolicMemory::new().with_block(AddressBase::Heap(95_001), 16);
        let after = before.clone().store(
            other.clone(),
            crate::kernel::test_terms::int32_literal_value(3),
        );
        let name = |memory: &crate::kernel::SymbolicMemory| {
            let memory = crate::kernel::intern_memory(memory.clone());
            AddressBase::Symbolic(crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &cell,
                crate::kernel::LoadKind::Int32,
                8,
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            ))
        };
        let (read_before, read_after) = (name(&before), name(&after));
        assert_ne!(read_before, read_after);
        let mut classes = EqualityGraph::default();
        let left = at(read_before, 8);
        let right = at(read_after, 8);
        // Pointer comparison never searches memory history, even when a
        // separate frame derivation could prove the cell unchanged.
        assert!(!classes.are_equal(&left, &right));
        let separated = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&other, &cell.clone()),
            false,
        );
        let load = |pointer: &Address| {
            let AddressBase::Symbolic(variable) = &pointer.base else {
                unreachable!()
            };
            let (memory, address) =
                crate::kernel::eval::registered_load_origin_for_variable(variable).unwrap();
            crate::kernel::test_terms::int32_read(ProgramPoint::at(&memory), address)
        };
        assert!(!crate::kernel::reasoning::memory_resolution::bitvector_operands_proven_equal_for_memory_resolution(
            MachineOperandView::Shared(&load(&left)), MachineOperandView::Shared(&load(&right)), &separated,
        ));
        // Separation alone is not an implicit request to reconstruct a frame.
        // An explicit preservation proof supplies the read equality itself.
        let supplied = separated.assume_condition_field(
            crate::kernel::test_terms::root_condition::int32_equal(load(&left), load(&right)),
            true,
        );
        assert!(crate::kernel::reasoning::memory_resolution::bitvector_operands_proven_equal_for_memory_resolution(
            MachineOperandView::Shared(&load(&left)), MachineOperandView::Shared(&load(&right)), &supplied,
        ));
        assert!(!classes.are_equal(&left, &right));
        // A checked caller can contribute that conclusion explicitly.
        classes.add_equality(&left, &right);
        assert!(classes.are_equal(&left, &right));
    }

    #[test]
    fn a_branch_extends_its_own_copy() {
        let mut trunk = EqualityGraph::default();
        trunk.add_equality(&at(symbolic(1), 0), &at(symbolic(2), 0));
        let mut branch = trunk.clone();
        branch.add_equality(&at(symbolic(2), 0), &at(symbolic(3), 0));
        assert!(branch.are_equal(&at(symbolic(1), 0), &at(symbolic(3), 0)));
        assert!(!trunk.are_equal(&at(symbolic(1), 0), &at(symbolic(3), 0)));
    }

    fn named_load(memory: &SharedMemory, address: &Address) -> Address {
        at(
            AddressBase::Symbolic(crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at((memory).memory()),
                address,
                crate::kernel::LoadKind::Int32,
                8,
                &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            )),
            0,
        )
    }

    #[test]
    fn load_congruence_is_independent_of_equality_insertion_order() {
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(201), 16));
        let p = at(symbolic(202), 0);
        let q = at(symbolic(203), 16);
        let lp = named_load(&memory, &at(p.base.clone(), 8));
        let lq = named_load(&memory, &at(q.base.clone(), 24));
        let x = at(symbolic(204), 0);
        let y = at(symbolic(205), 0);
        let equations = [
            (p, q),
            (at(lp.base.clone(), 4), x.clone()),
            (at(lq.base.clone(), 12), y.clone()),
        ];
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let mut classes = EqualityGraph::default();
            for index in order {
                classes.are_equal(&lp, &lq); // registration before and between merges
                classes.add_equality(&equations[index].0, &equations[index].1);
            }
            assert!(classes.are_equal(&lp, &lq), "{order:?}");
            assert!(classes.are_equal(&at(x.base.clone(), 8), &y), "{order:?}");
            assert!(!classes.are_equal(&x, &y), "different load displacements");
            classes.add_equality(&at(symbolic(206), 0), &at(symbolic(207), 0));
            assert!(
                classes.are_equal(&lp, &lq),
                "extra facts must preserve equality"
            );
        }
    }

    #[test]
    fn nested_load_congruence_propagates_a_late_merge_without_a_depth_cutoff() {
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(301), 16));
        let p = at(symbolic(302), 0);
        let q = at(symbolic(303), 0);
        let mut left = p.clone();
        let mut right = q.clone();
        for _ in 0..12 {
            left = named_load(&memory, &left);
            right = named_load(&memory, &right);
        }
        let mut classes = EqualityGraph::default();
        assert!(!classes.are_equal(&left, &right));
        classes.add_equality(&p, &q);
        assert!(classes.are_equal(&left, &right));
        // A newly named parent after closure must see the existing congruence.
        let later_left = named_load(&memory, &at(left.base.clone(), 8));
        let later_right = named_load(&memory, &at(right.base.clone(), 8));
        assert!(classes.are_equal(&later_left, &later_right));
    }

    #[test]
    fn congruence_registration_and_merges_are_isolated_between_branches() {
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(401), 16));
        let p = at(symbolic(402), 0);
        let q = at(symbolic(403), 0);
        let lp = named_load(&memory, &p);
        let lq = named_load(&memory, &q);
        let x = at(symbolic(404), 0);
        let y = at(symbolic(405), 0);
        let mut trunk = EqualityGraph::default();
        trunk.add_equality(&lp, &x);
        trunk.add_equality(&lq, &y);
        let sibling = trunk.clone();
        let mut branch = trunk.clone();
        branch.add_equality(&p, &q);
        assert!(branch.are_equal(&x, &y));
        assert!(!trunk.are_equal(&x, &y));
        assert!(!sibling.are_equal(&x, &y));
        assert!(!EqualityGraph::default().are_equal(&lp, &lq));
    }

    #[test]
    fn restricted_context_drops_derived_load_equalities() {
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(801), 16));
        let p = at(symbolic(802), 0);
        let q = at(symbolic(803), 0);
        let x = at(symbolic(804), 0);
        let y = at(symbolic(805), 0);
        let lp = named_load(&memory, &p);
        let lq = named_load(&memory, &q);
        let address = StoredConditionTerm::address_equal(&p, &q);
        let selected = [
            (StoredConditionTerm::address_equal(&lp, &x.clone()), true),
            (StoredConditionTerm::address_equal(&lq, &y.clone()), true),
        ];
        let mut context = PureFactContext::new().assume_condition_field(address.clone(), true);
        for (condition, value) in &selected {
            context = context.assume_condition_field(condition.clone(), *value);
        }
        assert!(context.pointers_known_equal(&x, &y));
        let restricted = context.restricted_to_stored_facts(&selected, &[]);
        assert!(!restricted.pointers_known_equal(&x, &y));
        assert!(context.pointers_known_equal(&x, &y));
    }

    #[test]
    fn affine_spelling_order_does_not_depend_on_atom_interning_order() {
        use crate::kernel::test_terms::{
            int32_variable, scaled_int32_root, scaled_int64_root, uint64_var,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let high = scaled_int32_root(int32_variable(987_002), 4);
        let low = scaled_int32_root(int32_variable(987_001), 4);
        let wide = scaled_int64_root(uint64_var(Variable(987_003)), 8, true);
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let high_form = AffineOffset::of(&high).unwrap();
        let low_form = AffineOffset::of(&low).unwrap();
        let sum = high_form.checked_add(&low_form).unwrap();
        let ordered = AddressOffset::add(AddressOffset::add(AddressOffset::constant(0), low), high);
        assert_eq!(sum.to_offset_term(), Some(ordered.clone()));
        let mixed = AffineOffset::of(&wide).unwrap().checked_add(&sum).unwrap();
        assert_eq!(
            mixed.to_offset_term(),
            Some(AddressOffset::add(ordered, wide))
        );
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }

    #[test]
    fn shifted_raw_pointer_reads_import_only_exact_retained_dependencies() {
        let base = Address::symbolic(Variable(51_401));
        let address = base.offset_by_bytes(8);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let ProgramValue::Pointer(raw) = memory
            .memory()
            .symbolic_pointer_load_here(&address, ProgramType::Int32.ptr())
        else {
            panic!("typed pointer read");
        };
        let named = Address::loaded_value(&memory, &address);
        let model = Address::symbolic(Variable(51_402));
        let mut graph = EqualityGraph::default();
        let sibling = graph.clone();
        graph.add_equality(&named, &model);
        // Do not query the undisplaced raw pointer first: that would import
        // its definition and mask a missed dependency of the field address.
        assert!(graph.are_equal(
            &raw.address().offset_by_bytes(24),
            &model.offset_by_bytes(24)
        ));
        assert!(!sibling.are_equal(
            &raw.address().offset_by_bytes(24),
            &model.offset_by_bytes(24)
        ));
        let cell_bits =
            crate::kernel::test_terms::int32_read(ProgramPoint::at(&memory), address.clone());
        // The pointee width does not enter a read's identity; displacement does.
        let other_stride =
            Address::loaded_from_operand(crate::kernel::MachineOperandView::Shared(&cell_bits))
                .unwrap();
        assert_eq!(&other_stride, raw.address());
        assert!(!graph.are_equal(
            &other_stride.offset_by_bytes(16),
            &model.offset_by_bytes(24)
        ));
        // Arithmetic resemblance supplies no read identity: an address
        // indexed by the cell's scalar is not the read.
        let scalar_indexed =
            base.offset_by_elements(crate::kernel::MachineOperandView::Shared(&cell_bits), 8);
        assert!(!graph.are_equal(
            &scalar_indexed.offset_by_bytes(24),
            &model.offset_by_bytes(24)
        ));
        let later = crate::kernel::intern_memory(memory.memory().clone().store(
            address.clone(),
            ProgramValue::UInt64(crate::kernel::test_terms::retained_uint64(
                crate::kernel::test_terms::int64_literal(9),
            )),
        ));
        let ProgramValue::Pointer(changed) = later
            .memory()
            .symbolic_pointer_load_here(&address, ProgramType::Int32.ptr())
        else {
            panic!("typed pointer read");
        };
        assert!(!graph.are_equal(
            &changed.address().offset_by_bytes(24),
            &model.offset_by_bytes(24)
        ));
    }

    #[test]
    fn scalar_read_congruence_keeps_distinct_store_points() {
        use crate::kernel::{ExecutionState, LoadKind, ProgramValue};

        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::new(
            AddressBase::Concrete("local:scalar-versions".into()),
            AddressOffset::constant(0),
        );
        let entry = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("local:scalar-versions", 8));
        let store = |value: ProgramValue, kind| {
            let memory = entry.memory().clone().store(slot.clone(), value);
            entry
                .clone()
                .with_memory(memory)
                .program_point()
                .indexed_integer_version(&slot, kind)
                .unwrap()
        };
        let cases = [
            (
                MachineIntegerType::Int32,
                crate::kernel::test_terms::int32_literal_value(3),
            ),
            (MachineIntegerType::UInt64, ProgramValue::uint64_literal(3)),
        ];
        for (format, value) in cases {
            let kind = LoadKind::of_type(format.program_type()).unwrap();
            let first = store(value.clone(), kind);
            let second = store(value, kind);
            assert_eq!(first.seen_memory(), second.seen_memory());
            assert_ne!(first.id(), second.id());
            let [first, second] = [first, second].map(|point| {
                crate::kernel::eval::select_exact_scalar_cell(
                    &point,
                    &slot,
                    kind,
                    kind.byte_width(),
                )
                .selected_scalar_operand(format, kind)
            });
            let graph = EqualityGraph::default();
            let equal = if format == MachineIntegerType::Int32 {
                graph.are_int32_equal(&first, &second)
            } else {
                graph.are_uint64_equal(&first, &second)
            };
            assert!(!equal, "{kind:?} congruence must retain the source point");
        }
    }

    #[test]
    fn scalar_read_congruence_imports_shifted_raw_pointer_dependencies() {
        let address = Address::symbolic(Variable(51_411)).offset_by_bytes(8);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let ProgramValue::Pointer(raw) = memory
            .memory()
            .symbolic_pointer_load_here(&address, ProgramType::Int32.ptr())
        else {
            panic!("typed pointer read");
        };
        let named = Address::loaded_value(&memory, &address);
        let model = Address::symbolic(Variable(51_412));
        // A typed four-byte `int` read, as its producer builds it.
        let kind = crate::kernel::LoadKind::Int32;
        let read = |pointer: &Address| {
            crate::kernel::eval::select_exact_scalar_cell(
                &ProgramPoint::at(&memory),
                pointer,
                kind,
                kind.byte_width(),
            )
            .selected_scalar_operand(MachineIntegerType::Int32, kind)
        };
        let source = read(&raw.address().offset_by_bytes(24));
        let target = read(&model.offset_by_bytes(24));
        let expected = KernelTerm::int32_literal(7);
        for read in [&source, &target] {
            assert!(matches!(
                read.node(),
                crate::kernel::KernelTermNode::MemoryLoad { .. }
            ));
            assert_eq!(
                crate::kernel::eval::scalar_read_observation(
                    crate::kernel::MachineOperandView::Shared(read)
                )
                .unwrap()
                .bytes,
                4
            );
        }
        let mut graph = EqualityGraph::default();
        graph.add_equality(&named, &model);
        let sibling = graph.clone();
        // Neither a pointer comparison nor a redundant field-address fact
        // may be needed before the scalar producer and consumer connect.
        graph.add_int32_equality(&source, &expected);
        let equal = graph.are_int32_equal(&target, &expected);
        assert!(equal, "source={source:?}; target={target:?}");
        assert!(!sibling.are_int32_equal(&target, &expected));
    }

    /// Each list a graph keeps by parent links is freed in a loop: a graph
    /// with many merges or deferred comparisons drops on a small stack, and a
    /// fork that shares the list still reads all of it.
    #[test]
    fn long_histories_are_freed_without_recursion() {
        use crate::kernel::test_terms::int32_var;
        const LENGTH: u64 = 6_000;
        std::thread::Builder::new()
            .stack_size(512 << 10)
            .spawn(|| {
                let _session = crate::kernel::VerificationSession::enter();
                let mut words = EqualityGraph::default();
                let word = |index| int32_var(Variable(986_000 + index));
                for index in 0..LENGTH {
                    words.add_int32_equality(&word(index), &word(index + 1));
                }
                let fork = words.clone();
                drop(words);
                assert!(fork.are_int32_equal(&word(0), &word(LENGTH)));
                drop(fork);

                let mut addresses = EqualityGraph::default();
                let address = |index| at(symbolic(996_000 + index), 0);
                for index in 0..LENGTH {
                    addresses.add_equality(&address(index), &address(index + 1));
                }
                let fork = addresses.clone();
                drop(addresses);
                assert_eq!(fork.class_cursor().pointers as u64, LENGTH);
                drop(fork);

                let mut comparison = None;
                for _ in 0..LENGTH {
                    let zero = crate::kernel::IntegerTerm::constant_i64(0);
                    comparison = Some(std::sync::Arc::new(PendingIntegerComparison {
                        op: Op::LessThan,
                        operands: [zero.clone().into(), zero.into()],
                        value: true,
                        parent: comparison,
                    }));
                }
                drop(comparison);
            })
            .expect("a small-stack thread")
            .join()
            .expect("a long history is freed in a loop");
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/equality_graph/tests.rs");
    }
}

#[cfg(test)]
mod boolean_cast_dependency_tests {
    use super::*;
    #[test]
    fn pointer_discovery_retains_the_selected_imported_read() {
        use crate::kernel::{KernelTerm, LoadKind, ProgramType, WrittenWordSlot};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(999_585));
        let point = crate::kernel::ExecutionState::new()
            .program_point()
            .for_exact_read();
        let slot = WrittenWordSlot::Read(
            crate::kernel::WrittenMachineRead::named(
                point.clone(),
                Box::new(pointer.clone()),
                LoadKind::Int32,
            ),
            Default::default(),
        );
        let read = KernelTerm::owned_imported_scalar(ProgramType::Int32, slot);
        let discover = || {
            EqualityGraph::expression_pointer_operands(
                [MachineOperandView::Shared(&read)],
                [],
                [],
                [],
                &mut Default::default(),
            )
        };
        // An unrecorded word read can cover a whole pointer. Only a
        // selected four-byte access may supply the graph's Int32 edge.
        assert!(discover().is_empty());
        crate::kernel::eval::record_read_access_width(&point, &pointer, LoadKind::Int32, 4);
        assert_eq!(discover(), std::slice::from_ref(&pointer));
        crate::kernel::eval::record_read_access_width(&point, &pointer, LoadKind::Int32, 8);
        assert!(discover().is_empty());
        let Some(WrittenWordSlot::Read(_, output)) = read.node().written_word_slot() else {
            panic!("expected a read slot");
        };
        assert!(output.get().is_none());
    }

    #[test]
    fn machine_call_pointer_discovery_leaves_pointer_and_array_slots_cold() {
        use crate::kernel::{KernelTerm, KernelTermExport, KernelType, ProgramType};
        let _session = crate::kernel::VerificationSession::enter();
        let addresses = [999_583, 999_584].map(|id| Address::symbolic(Variable(id)));
        let [pointer, array_pointer] = addresses.clone().map(|address| {
            KernelTerm::shared_pointer_value(
                Pointer::new(address, ProgramType::Int32.ptr())
                    .shared()
                    .clone(),
            )
        });
        let array =
            KernelTerm::shared_array_reference(None, array_pointer.clone(), ProgramType::Int32)
                .unwrap();
        let call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "reads_two_cells".into(),
            vec![pointer.clone(), array.clone()],
        );
        let exports = KernelTermExport::machine_export_count();
        let seen = EqualityGraph::expression_pointer_operands(
            [MachineOperandView::Shared(&call)],
            [],
            [],
            [],
            &mut Default::default(),
        );
        assert_eq!(seen.len(), 2);
        for address in addresses {
            assert!(seen.contains(&address));
        }
        for argument in [pointer, array_pointer, array] {
            assert!(!argument.has_cached_native_argument());
        }
        assert!(!call.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn integer_calls_register_unconditional_addresses_without_exporting_a_pointer_choice() {
        use crate::kernel::{KernelTerm, KernelType, ProgramType};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = |name| {
            KernelTerm::variable(
                KernelType::Program(ProgramType::Int32.ptr()),
                Variable(name),
            )
        };
        let choice = KernelTerm::written_conditional([
            KernelTerm::variable(KernelType::Bool, Variable(999_585)),
            pointer(999_586),
            pointer(999_587),
        ])
        .unwrap();
        let argument = pointer(999_588);
        let call = KernelTerm::fixture_call(
            KernelType::Integer,
            "selected_cell".into(),
            vec![argument, choice],
        );
        let conversions = crate::omt_census::conversion_count();
        let seen = EqualityGraph::expression_pointer_operands(
            [],
            [],
            [IntegerOperand::Root(&call)],
            [],
            &mut Default::default(),
        );
        assert_eq!(seen, [Address::symbolic(Variable(999_588))]);
        assert!(!call.has_cached_machine_leaf());
        assert_eq!(crate::omt_census::conversion_count(), conversions);
    }

    #[test]
    fn shared_boolean_cast_pointer_discovery_keeps_native_opacity() {
        use crate::kernel::{KernelTerm, KernelTermExport, SharedMachineIntegerTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::boolean_cast(
            MachineIntegerType::Int32,
            KernelTerm::address_equal_raw(
                [999462, 999463].map(|id| Address::symbolic(Variable(id)).into_shared()),
            ),
        );
        let exports = KernelTermExport::machine_export_count();
        for argument in [
            PureFunctionArgument::from(crate::kernel::test_terms::int32_value(&root)),
            PureFunctionArgument::from(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap(),
            ),
        ] {
            let application =
                SharedPureApplication::intern("boolean_pointer_discovery".into(), vec![argument]);
            assert!(
                EqualityGraph::expression_pointer_operands(
                    [],
                    [],
                    [],
                    [&application],
                    &mut Default::default()
                )
                .is_empty()
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn root_formed_algebraic_arguments_register_pointers_without_export() {
        use crate::kernel::{AlgebraicArgument, KernelTermImport, TypeParameterName};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = TypeParameterName::intern("GraphPointerArgT").algebraic_type();
        let term = |node| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node,
        };
        let address = Address::symbolic(Variable(999_571));
        let read = term(AlgebraicTermNode::MemoryLoad {
            point: crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory(
                crate::kernel::SymbolicMemory::new(),
            )),
            pointer: Box::new(address.clone()),
        });
        let variable = term(AlgebraicTermNode::Variable(Variable(999_572)));
        let conditional = term(AlgebraicTermNode::If {
            condition: StoredConditionTerm::variable(Variable(999_573)),
            then_term: Box::new(read.clone()),
            else_term: Box::new(variable.clone()),
        });
        let walk = |argument: AlgebraicArgument| {
            let application = SharedPureApplication::intern(
                "graph_pointer_argument".into(),
                vec![PureFunctionArgument::Algebraic(argument)],
            );
            EqualityGraph::expression_pointer_operands(
                [],
                [],
                [],
                [&application],
                &mut Default::default(),
            )
        };
        // A constructor visits its fields by kind and a call its arguments.
        let field_address = Address::symbolic(Variable(999_574));
        let constructor = |fields: Vec<(AlgebraicValueType, AlgebraicValue)>| {
            let (types, values) = fields.into_iter().unzip();
            let mut term = crate::kernel::KernelMatch::test_scrutinee(types);
            term.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: values,
            };
            term
        };
        let fields = constructor(vec![
            (
                AlgebraicValueType::Program(crate::kernel::ProgramType::Int32),
                AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(999_575)),
            ),
            (
                AlgebraicValueType::Program(crate::kernel::ProgramType::Int32.ptr()),
                AlgebraicValue::Program(ProgramValue::Pointer(Pointer::new(
                    field_address.clone(),
                    crate::kernel::ProgramType::Int32.ptr(),
                ))),
            ),
        ]);
        let call = term(AlgebraicTermNode::PureFunctionApplication {
            name: "graph_pointer_call".into(),
            arguments: vec![
                PureFunctionArgument::algebraic(read.clone()),
                PureFunctionArgument::algebraic(fields.clone()),
            ],
        });
        for (native, expected) in [
            (read, vec![address.clone()]),
            (variable, Vec::new()),
            (conditional, Vec::new()),
            (fields, vec![field_address.clone()]),
            (call, vec![field_address, address]),
        ] {
            let root = KernelTermImport::default().algebraic(&native);
            assert!(AlgebraicArgument::is_root_argument(&root));
            // The old form registers the same pointers as the root.
            assert_eq!(walk(AlgebraicArgument::from(native)), expected);
            let conversions = crate::omt_census::conversion_count();
            assert_eq!(walk(AlgebraicArgument::from_root(root)), expected);
            assert_eq!(crate::omt_census::conversion_count(), conversions);
        }
        // A Bool field is opaque to this address projection in either form.
        let flag = constructor(vec![(
            AlgebraicValueType::Program(crate::kernel::ProgramType::Bool),
            AlgebraicValue::Program(
                KernelTerm::variable(KernelType::Bool, Variable(999_576))
                    .boolean_value()
                    .expect("Bool field"),
            ),
        )]);
        let root = KernelTermImport::default().algebraic(&flag);
        assert_eq!(
            walk(AlgebraicArgument::from_root(root)),
            walk(AlgebraicArgument::from(flag))
        );
    }
}

#[cfg(test)]
mod function_read_tests;

#[cfg(test)]
mod compound_read_tests;
