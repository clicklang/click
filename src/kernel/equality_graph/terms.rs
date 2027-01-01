//! Typed congruence closure over retained expression and observation keys.
//! A class id lives only in its persistent graph. Exact applications name
//! their operands, and the signature index replaces each with its current
//! root. Parent uses propagate late merges. The producer of a further
//! consequence supplies its rule, such as same-block cancellation,
//! constructor injectivity or a checked conversion. Congruence discharges
//! no memory access, overflow or other definedness obligation.

use super::{Address, AddressBase, AddressOffset, AffineOffset, MachineAtom, OffsetAtom, Variable};
use crate::kernel::primitives::{PaddedObjectMap, padded_starts_entering};
use crate::kernel::program_point::ReadKey;
use crate::kernel::{CarrierWidth, MachineBinaryOp, MachineIntegerType, ProgramPoint};
use crate::kernel::{OffsetTree, OffsetView};
use crate::persistent::{PersistentMap, PersistentSet};
use std::borrow::Cow;
use std::sync::Arc;

mod class_links;
mod congruence;
use class_links::ClassLinks;
pub(super) mod constants;
mod constructor_matches;
mod coverage_ranges;
pub(super) use coverage_ranges::{CoverageKind, CoverageQuery};
mod freed_places;
use constructor_matches::MatchCarrier;
mod integer_identities;
use integer_identities::IntegerUnit;
mod machine_relations;
mod reads;
mod shared_machine;
use reads::ReadResult;

mod unions;
use unions::{MergeRule, PendingUnions};

#[cfg(test)]
thread_local! {
    static POINTER_FACT_MERGE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) fn take_pointer_fact_merge_visits() -> usize {
    POINTER_FACT_MERGE_VISITS.with(|visits| visits.replace(0))
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::kernel::equality_graph) enum PointerFactKey {
    AddressSeparation,
    /// A stated distance. `None` files every statement of a pair, `Some` the
    /// ones at that element width.
    PointerDistance(Option<u32>),
    Predicate(u64),
    PredicateShape(String, usize, usize, crate::kernel::ProgramType),
    FunctionContracts,
    ObjectType(crate::kernel::effective_type::CAccessClass),
}

/// The type-erased source handle breaks the recursive Send/Sync type path
/// through checked fact metadata and memory construction. It retains the
/// original immutable allocation; its address is a safe shallow source key.
pub(super) trait PointerFactSource: Send + Sync {
    fn proposition(&self) -> &crate::kernel::Proposition;
}

impl PointerFactSource for crate::kernel::ExecutionPureFact {
    fn proposition(&self) -> &crate::kernel::Proposition {
        self.proposition()
    }
}

/// Pointer allocation identity makes repeat admission idempotent.
/// Search order is assigned by admission, independent of allocation order.
#[derive(Clone, Default)]
pub(super) struct PointerFactSources {
    identities: PersistentMap<usize, (usize, Arc<dyn PointerFactSource>)>,
}

impl PointerFactSources {
    pub(super) fn insert(&mut self, source: &Arc<dyn PointerFactSource>) -> usize {
        let identity = Arc::as_ptr(source) as *const () as usize;
        if let Some((order, _)) = self.identities.get(&identity) {
            return *order;
        }
        let order = self.identities.len();
        self.identities.insert(identity, (order, source.clone()));
        order
    }
}

pub(super) type PointerFactBucket =
    PersistentMap<String, PersistentMap<(bool, usize), Arc<dyn PointerFactSource>>>;

/// These tags keep signed division and wider integer operations distinct.
/// Congruence does not establish C/Rust arithmetic definedness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Int32Binary {
    UnsignedDivide,
    UnsignedRemainder,
    BitwiseXor,
    Other(MachineIntegerType, MachineBinaryOp),
}

impl Int32Binary {
    /// Sign-free operations on 32-bit words share a graph node. Division,
    /// remainder and right shift still read the source signedness.
    fn other(format: MachineIntegerType, op: MachineBinaryOp) -> Self {
        use MachineBinaryOp::*;
        debug_assert_eq!(format.bits(), 32);
        let format = match op {
            Add | Subtract | Multiply | ShiftLeft | BitwiseAnd | BitwiseOr | BitwiseXor => {
                MachineIntegerType::Int32
            }
            Divide | Remainder | ShiftRight => format,
        };
        Self::Other(format, op)
    }

    fn parts(self) -> (MachineIntegerType, MachineBinaryOp) {
        use MachineBinaryOp as Op;
        match self {
            Self::UnsignedDivide => (MachineIntegerType::UInt32, Op::Divide),
            Self::UnsignedRemainder => (MachineIntegerType::UInt32, Op::Remainder),
            Self::BitwiseXor => (MachineIntegerType::Int32, Op::BitwiseXor),
            Self::Other(format, op) => (format, op),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Int32Unary {
    Not,
    Cast(
        crate::kernel::MachineIntegerType,
        crate::kernel::MachineIntegerType,
    ),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum UInt64Binary {
    Add,
    Subtract,
    Multiply,
    Divide,
    Remainder,
    And,
    Or,
    Xor,
}

/// The same registered four-byte read accepted by `enqueue_scalar_read`.
/// A scalar variable without this typed producer metadata stays opaque.
pub(super) fn int32_read(
    term: crate::kernel::MachineOperandView<'_>,
) -> Option<(ProgramPoint, Address)> {
    let read = crate::kernel::eval::scalar_read_observation(term)?;
    (read.kind.is_word32() && read.bytes == 4).then_some((read.point, read.pointer))
}

pub(super) fn uint64_read(
    term: crate::kernel::MachineOperandView<'_>,
) -> Option<(ProgramPoint, Address)> {
    let kind = reads::word64_kind();
    if let Some(name) = term.variable() {
        if crate::kernel::registered_load_kind_for_variable(name) != Some(kind)
            || crate::kernel::registered_load_bytes_for_variable(name) != Some(8)
        {
            return None;
        }
        return crate::kernel::eval::registered_load_point_for_variable(name);
    }
    let (point, address, actual) = term.written_read_parts()?;
    (actual == kind).then(|| (point.clone(), address.clone()))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum IntegerOperation {
    Observe(crate::kernel::MachineIntegerType),
    Negate,
    Add,
    Subtract,
    Multiply,
    Quotient,
    Remainder,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Node {
    App(Application),
    IntegerAtom(crate::kernel::SharedIntegerTerm),
    Binder(congruence::ResultSort, congruence::scopes::Binder, usize),
    Template(
        crate::kernel::KernelType,
        Arc<congruence::scopes::Template>,
        usize,
    ),
    EmptyScope,
    MachineUnary(crate::kernel::BitvectorUnaryOp, crate::kernel::CarrierWidth),
    MachineBinary(
        crate::kernel::BitvectorBinaryOp,
        crate::kernel::CarrierWidth,
    ),
    IntegerToMachine(crate::kernel::MachineIntegerType),
    /// An exact machine input at its observation width. The retained
    /// spelling may have a different format from this bit carrier.
    Bits(CarrierWidth, MachineAtom),
    IntegerOperation(IntegerOperation),
    // The callee has one identity at its result sort and arity. The
    // argument applications retain the individual parameter domains.
    Function(congruence::ResultSort, Arc<str>, usize),
    Float(congruence::FloatHead),
    PointerFunctionIdentity(crate::kernel::SharedPureApplication),
    TypeParameter(String),
    TypeConstructor(crate::kernel::types::TypeHead, usize),
    Package(
        crate::kernel::AlgebraicType,
        crate::kernel::PackageOperation,
    ),
    AlgebraicVariable(crate::kernel::AlgebraicType, Variable),
    AlgebraicConstructor(crate::kernel::AlgebraicType, String, usize),
    Read(ReadKey, ReadResult),
    ArgumentTag(congruence::ArgumentTag),
    // Keep the constructor, its two origin domains and ordinary arguments
    // disjoint even for a null address and an empty application name.
    PointerConstructor {
        wide: bool,
    },
    ProvenanceOrigin(Arc<crate::kernel::execution_value::storage_keys::AddressKey>),
    BoundsOrigin(Arc<crate::kernel::execution_value::storage_keys::AddressKey>),
    Void,
    Constant(i64),
    Variable(Variable),
    BoolConstant(bool),
    BoolVariable(Variable),
    Choice(congruence::ResultSort),
    Guard(u64),
    /// The head of rule C1's cast `b as F` (Stage 5), applied to `b`'s
    /// class.
    BoolCast(crate::kernel::MachineIntegerType),
}

impl Node {
    fn literal(format: MachineIntegerType, bits: u128) -> Self {
        Self::Bits(
            CarrierWidth::native(format),
            MachineAtom::literal(format, bits),
        )
    }
}

// Operand IDs in an application are structural; in a signature they are
// current class roots. Constructor and width remain part of every signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Application {
    Apply(u64, u64),
    Condition(congruence::ConditionKind, u64, u64),
    UInt64Binary(UInt64Binary, u64, u64),
    UInt64Address(u64),
    Address(u64, u64),
    AddressShift(u64, i64),
    AddressOffset(u64, u64),
    Footprint(u64, u64),
    Add(u64, u64),
    Int32Add(u64, u64),
    Int32Binary(Int32Binary, u64, u64),
    Int32Unary(Int32Unary, u64),
    Int32Scaled(u64, i64),
    Int64Scaled(u64, i64, bool),
}

impl Application {
    /// The same description supplies the parent-use index and reindexing.
    /// A block, scale or displacement is a parameter, never a class id.
    fn inputs(&mut self) -> (&mut u64, Option<&mut u64>) {
        match self {
            Self::Apply(a, b)
            | Self::Condition(_, a, b)
            | Self::Add(a, b)
            | Self::UInt64Binary(_, a, b)
            | Self::Int32Add(a, b)
            | Self::Int32Binary(_, a, b)
            | Self::AddressOffset(a, b)
            | Self::Footprint(a, b) => (a, Some(b)),
            Self::Int32Unary(_, a)
            | Self::Address(_, a)
            | Self::UInt64Address(a)
            | Self::AddressShift(a, _)
            | Self::Int32Scaled(a, _)
            | Self::Int64Scaled(a, _, _) => (a, None),
        }
    }

    fn operands(mut self) -> impl Iterator<Item = u64> {
        let (a, b) = self.inputs();
        std::iter::once(*a).chain(b.copied())
    }

    fn signature(mut self, classes: &TermClasses) -> Self {
        use congruence::ConditionKind::*;
        let (a, b) = self.inputs();
        *a = classes.root(*a);
        if let Some(b) = b {
            *b = classes.root(*b);
        }
        // The input log and the application retain their written order.
        // Look up symmetric relations and word XOR by ordered classes.
        // XOR's written atom order can change after a recorded read.
        if let Self::Int32Binary(Int32Binary::BitwiseXor, a, b)
        | Self::Condition(
            AddressEq
            | PointerEq
            | PointerCasesEq
            | OffsetEq
            | MachineEq(_)
            | AlgebraicEq
            | BoolEq
            | FloatIdentity(_)
            | Integer(
                crate::kernel::IntegerComparisonOperator::Equal
                | crate::kernel::IntegerComparisonOperator::NotEqual,
            ),
            a,
            b,
        ) = &mut self
            && *a > *b
        {
            std::mem::swap(a, b);
        }
        self
    }
}

#[derive(Clone, Copy)]
pub(in crate::kernel) struct TermClassMerge {
    pub(in crate::kernel) moved: u64,
    pub(in crate::kernel) kept: u64,
}
#[derive(Clone)]
struct MergeHistory {
    depth: usize,
    merge: TermClassMerge,
    parent: Option<Arc<MergeHistory>>,
}

impl Drop for MergeHistory {
    fn drop(&mut self) {
        super::release_parents(self.parent.take(), |node| node.parent.take());
    }
}

// This is disposable derived state, not proof-context storage. Forking starts
// an empty local cache in constant work instead of copying a growing table.
#[derive(Default)]
struct RootLookupCache(std::cell::RefCell<crate::id_hash::U64Map<(usize, u64)>>);

impl Clone for RootLookupCache {
    fn clone(&self) -> Self {
        Self::default()
    }
}

/// One cast of rule C1 in the term classes: its condition node and the
/// classes of the constants 0 and 1 at its format.
#[derive(Clone, Copy, Debug)]
pub(super) struct BoolCastLink {
    condition: u64,
    zero: u64,
    one: u64,
}

/// Narrow and wide spellings kept for each additive equivalence class.
type AdditiveSpellings<T> = PersistentMap<u64, (Option<Arc<T>>, Option<Arc<T>>)>;

/// The position of the symbolic index and the positive stride of an `int32`
/// product whose byte offset can name an element.
pub(super) fn byte_product_stride(
    [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
) -> Option<(usize, i64)> {
    let (index, stride) = match (left.word32_constant(), right.word32_constant()) {
        (None, Some(stride)) => (0, stride),
        (Some(stride), None) => (1, stride),
        _ => return None,
    };
    (2..=i32::MAX as u32)
        .contains(&stride)
        .then_some((index, i64::from(stride)))
}

/// The terms of one class that stated equalities name: the words of 64-bit
/// equalities that mention an address, and the pointers of pointer ones,
/// with those that start a memory's padded objects. A
/// read finds in `pointers` the other names of its bytes, also where only
/// congruence makes them equal to its own.
#[derive(Clone, Default)]
pub(super) struct StatedEndpoints {
    pub(super) words: PersistentSet<MachineAtom>,
    pub(super) pointers: PersistentSet<Address>,
}

#[derive(Clone, Default)]
struct StatedIndex {
    endpoints: PersistentMap<u64, StatedEndpoints>,
    /// The pointers an endpoint is computed from by an index, each with those
    /// endpoints: `q` with `q + i` for `r == q + i`. No other lookup from `q`
    /// alone reaches `r`.
    indexed_from: PersistentMap<Address, PersistentSet<Address>>,
    /// The padded objects whose starts `endpoints` files beside the pointers
    /// of equalities: a clause may name one by a load no equality mentions.
    padded: PaddedObjectMap,
}

fn union_into_larger<T: Clone + Ord>(
    left: PersistentSet<T>,
    right: PersistentSet<T>,
) -> PersistentSet<T> {
    let (mut larger, smaller) = if left.len() > right.len() {
        (left, right)
    } else {
        (right, left)
    };
    for member in smaller.iter() {
        crate::instrumentation::record_deterministic_work(1);
        larger = larger.with_value(member.clone());
    }
    larger
}

/// The original operands survive every merge. Only the key used to find a
/// congruent application changes when an operand acquires another root.
#[derive(Clone, Copy)]
struct RegisteredApplication {
    written: Application,
    signature: Application,
}

#[derive(Clone, Default)]
pub(super) struct TermClasses {
    #[cfg(test)]
    sorts: unions::Sorts,
    // Derived residue operations use shallow graph IDs. Repeated cancellation
    // of shared prefixes reuses this cache; a restriction starts a new graph.
    modular_word_operations: PersistentMap<(MachineBinaryOp, u64, u64), u64>,
    // Only the 8- and 16-bit masks and sign bits used by narrow casts.
    narrow_cast_constants: PersistentMap<u32, u64>,
    // Exact shared operands retain their handles. Class IDs are stable even
    // after union; callers use root(), and persistent clones isolate branches.
    shared_machine_classes:
        PersistentMap<(u64, crate::kernel::CarrierWidth), (crate::kernel::KernelTerm, u64)>,
    // Exact word identities let cold queries share an admitted application
    // across written read points without registering a second producer.
    nested_word_classes: PersistentMap<MachineAtom, u64>,
    // Boolean connectives and the pointer choices inside their comparisons.
    condition_parts: PersistentMap<u64, (crate::kernel::KernelTerm, u64)>,
    shared_float_classes: PersistentMap<u64, (crate::kernel::KernelTerm, u64)>,
    // Only closed binders live here. An open body is memoized locally by
    // term and lexical scope, never under the name of a free expression.
    binder_classes: PersistentMap<u64, (crate::kernel::KernelTerm, u64)>,
    /// Classes of algebraic values interned from their roots, by storage
    /// key: equal values reach one class without walking their roots again.
    /// Bucketed by fingerprint; keys compare by equality, which is pointer
    /// identity for canonical keys.
    algebraic_root_classes: PersistentMap<
        u64,
        Vec<(
            crate::kernel::execution_value::storage_keys::AlgebraicStorageKey,
            u64,
        )>,
    >,
    scalar_witnesses: constants::ScalarWitnesses,
    scalar_conflicts: PersistentSet<u64>,
    /// Source propositions follow address and condition classes. Only the moved class is
    /// visited on union; queries select one key and never enumerate aliases.
    pointer_facts: PersistentMap<u64, PersistentMap<PointerFactKey, PointerFactBucket>>,
    coverage_ranges: [coverage_ranges::CoverageRanges; coverage_ranges::KINDS],
    // One exact constructor witness per typed model class. Only a selected
    // equality's root operands are retained, once, so nested models are not
    // copied at every subtree. Union carries this witness in constant work.
    algebraic_constructors: PersistentMap<u64, Arc<crate::kernel::StoredAlgebraicTerm>>,
    // Constructor heads by variant and arity, and one interned constructor
    // application per class. Union compares the two classes' applications:
    // one variant joins their fields (injectivity), two variants make the
    // context empty. Each union reads only its two witnesses.
    // Each head already identifies the datatype, variant and arity,
    // or the complete pointer shape. Lookup needs only the arity.
    constructor_heads: PersistentMap<u64, usize>,
    // Key by canonical application identity. Ordering two nested applications
    // structurally would re-walk their shared prefixes on every lookup.
    quotations: Option<imbl::HashMap<crate::kernel::AlgebraicValueType, u64>>,
    constructor_applications: PersistentMap<u64, u64>,
    argument_tags: PersistentSet<u64>,
    condition_kinds: PersistentSet<(congruence::ConditionKind, bool)>,
    // Truth is an annotation of a condition class, not a union between all
    // true facts. Unrelated order facts must not create value equivalences.
    condition_truth: PersistentMap<u64, u8>,
    // The truth of each `Bool` binder's admitted facts, kept whether or not a
    // `Bool` value has interned the binder yet, so a binder interned later
    // starts with it and the answer does not depend on the order facts were
    // admitted in. One entry per binder fact; nothing reads it but interning.
    bool_binder_truth: PersistentMap<crate::kernel::Variable, u8>,
    // Rule C1's link (Stage 5): each class holding a cast `b as F` names
    // `b`'s condition node and the classes of the constants 0 and 1 at `F`;
    // each condition class names its casts. A truth reaching the condition
    // merges the cast with its constant, and a constant reaching the cast
    // gives the condition its truth. Two links per cast, nothing scanned.
    bool_cast_links: PersistentMap<u64, BoolCastLink>,
    condition_casts: PersistentMap<u64, PersistentSet<u64>>,
    // Unions a truth asked for while a merge was running, made once it ends.
    pending_cast_unions: PendingUnions,
    closing: bool,
    // The cross-format relations R0, R-dist and R-comp (`machine_relations`):
    // the head each machine operator or conversion node names; per class,
    // its sign-free operators by format and operator, the conversions
    // applied to it by kind, and the conversions it holds by kind; and the
    // pairs already fired. Each per-class map holds one entry per kind, so a
    // union moves and fires a bounded number of entries.
    machine_heads: PersistentMap<u64, machine_relations::MachineHead>,
    class_operators: PersistentMap<
        u64,
        PersistentMap<
            (
                machine_relations::OperatorFormat,
                machine_relations::SignFree,
            ),
            u64,
        >,
    >,
    casts_of_class: PersistentMap<u64, PersistentMap<machine_relations::CastKey, u64>>,
    class_casts: PersistentMap<u64, PersistentMap<machine_relations::CastKey, u64>>,
    fired_machine_relations: PersistentSet<(u64, u64)>,
    pending_machine_relations: machine_relations::PendingRelations,
    relating_machine_terms: bool,
    // Constant signed int32 bounds belong to a value class, not a spelling.
    // A class union intersects two intervals in constant local work.
    signed_int32_intervals: PersistentMap<u64, (i64, i64)>,
    // Completeness metadata for affine interval consumers, not equality facts.
    // Propagates once per affected class/application through indexed uses.
    non_affine_classes: PersistentSet<u64>,
    // Literal byte offsets. Each is its own affine coordinate, whatever
    // symbolic offset its class also holds.
    literal_offsets: PersistentSet<u64>,
    affine_applications: PersistentMap<u64, PersistentSet<u64>>,
    // Only dependencies of an actual address receive an entry. An empty
    // entry remembers that these dependencies have already been linked.
    affine_uses: PersistentMap<u64, PersistentSet<u64>>,
    // Only applications with literal-folding rules need revisiting when an
    // existing class first learns a constant. Boolean observations do not.
    constant_uses: PersistentMap<u64, PersistentSet<u64>>,
    non_affine_address_blocks: PersistentSet<AddressBase>,
    // The block each merged block was moved into, for a mark that arrives
    // after the merge: `shift_addresses` leaves an address whose displacement
    // it cannot spell in the old block. A block moves into one of no less
    // weight, so these chains are short.
    moved_blocks: PersistentMap<AddressBase, AddressBase>,
    address_blocks: PersistentMap<u64, AddressBase>,
    history: Option<Arc<MergeHistory>>,
    address_uses: PersistentMap<AddressBase, PersistentMap<u64, Arc<AddressOffset>>>,
    address_nodes: PersistentSet<u64>,
    // A displacement definition is permanent for one raw address spelling.
    // Repeated queries reuse it without re-registering its base or closure.
    registered_address_shifts: PersistentSet<(u64, u64)>,
    // The displacement of each registered shifted address whose numeric sum
    // no read has needed yet: `read_address` defines it on first use, so an
    // address that is never read (a resource's) adds no numeric nodes.
    numeric_shifts: PersistentMap<u64, (u64, i64)>,
    // One explicit pointer spelling per numeric-address class. This is byte
    // geometry only: numeric equality must never merge pointer provenance.
    numeric_addresses: PersistentMap<u64, Address>,
    // The address node of each registered (block, raw offset) spelling. Its
    // affine definition is permanent, so a repeated registration (every
    // pointer equality query registers both sides) returns it after interning
    // the offset, without renormalizing or reclosing. Keys are shallow IDs.
    registered_addresses: PersistentMap<(u64, u64), u64>,
    // One offset witness per exact block in each address class. When address
    // classes merge, a shared block proves its two offsets equal. Small-side
    // class union visits only moved witnesses, never ambient pointer facts.
    offsets_by_address_block: PersistentMap<u64, PersistentMap<u64, u64>>,
    // Addresses that explicitly use each offset class, indexed by exact block.
    // An offset predicate query visits only its operands' registered addresses.
    addresses_by_offset: PersistentMap<u64, PersistentMap<u64, u64>>,
    // Retained concrete address evidence follows typed class merges. This
    // disambiguates parameters sharing the external address-space block.
    storage_addresses: PersistentMap<u64, Option<Address>>,
    // One freed allocation base per address class; see
    // `EqualityGraph::freed_spellings`.
    freed_addresses: PersistentMap<u64, Address>,
    freed_places: freed_places::FreedPlaces,
    /// Pointers a comparison found to have one numeric address, whose places
    /// are related when the closure ends.
    compared_addresses: imbl::Vector<(AddressOffset, AddressOffset)>,
    // One producer-registered additive spelling per index width and address
    // class. A narrow spelling must not discard the wide coordinate whose
    // bounds justify a borrow. Queries never enumerate class members.
    additive_addresses: AdditiveSpellings<Address>,
    // The offset views of same-block pointer equations. These checked
    // producer spellings carry no block identity and are applied only in the
    // query's own block.
    additive_offsets: AdditiveSpellings<AddressOffset>,
    alignment_witnesses: PersistentMap<u64, (u64, Address)>,
    // Byte products `x * K` whose `int32` multiplication the context knows
    // does not wrap, keyed by the id of the product's shared kernel term,
    // which the entry retains so that the id keeps naming it: the element
    // index `x` and stride `K` their byte offset is one exact offset with.
    defined_byte_products: PersistentMap<
        u64,
        (
            crate::kernel::KernelTerm,
            crate::kernel::SharedMachineIntegerTerm,
            i64,
        ),
    >,
    // The registered byte-offset node `Int32Scaled { x * K, 1 }` of each such
    // product spelling, keyed the same way, so a fact admitted after the node
    // finds it without a scan.
    byte_product_nodes: PersistentMap<u64, (crate::kernel::KernelTerm, u64)>,
    // One zero-offset pointer read or pure-call value per class. Congruence emits only
    // newly identified pairs for the legacy affine/index projection.
    pointer_value_witnesses: PersistentMap<u64, AddressBase>,
    pointer_values: PersistentMap<u64, crate::kernel::Pointer>,
    bounds_values: PersistentMap<u64, crate::kernel::Pointer>,
    read_domains: crate::kernel::pointer_provenance::ValueClasses<Address>,
    read_provenance_nodes: PersistentMap<Address, u64>,
    // Every registered opaque origin, including symbols and complete reads.
    // A domain query reads this index without registering terms or reads.
    bounds_origin_nodes: PersistentMap<Address, u64>,
    pointer_value_merges: imbl::Vector<(AddressBase, AddressBase)>,
    // Addresses of complete pointer values found equal by a class merge,
    // for the block layer to join as a stated pointer equality does.
    pointer_address_merges: imbl::Vector<(crate::kernel::Address, crate::kernel::Address)>,
    nodes: PersistentMap<Node, u64>,
    load_blocks: PersistentMap<AddressBase, u64>,
    // Typed scalar reads already queued for registration.
    registered_scalar_reads: PersistentSet<u64>,
    // Registration dependencies are drained before any public answer. Keeping
    // this worklist iterative handles loads used as indices of further loads.
    pending_scalar_reads: Vec<(
        u64,
        ProgramPoint,
        crate::kernel::Address,
        crate::kernel::LoadKind,
    )>,
    // Signed 8-, 16- and 128-bit reads still to be related to their cell's
    // unsigned read by the sign cast (R-mem), with the signed read's kind.
    pending_signed_reads: Vec<(
        u64,
        ProgramPoint,
        crate::kernel::Address,
        crate::kernel::LoadKind,
    )>,
    // `uint32` reads still to be related to their cell's `int32` read by σ
    // (R-mem at 32 bits).
    pending_unsigned_word_reads: Vec<(u64, ProgramPoint, crate::kernel::Address)>,
    // An exact read of a program T and the read at the last change to
    // its object. Join them once their enclosing terms are registered.
    pending_parameter_reads: Vec<(u64, u64)>,
    // The endpoints of stated equalities, by class: a consumer that needs a
    // stated fact about a term finds the facts of every term equal to it.
    // A merge moves the smaller set.
    // One allocation, as every recursive proof step holds this structure.
    stated: Arc<StatedIndex>,
    pending_pointer_calls: Vec<(u64, crate::kernel::SharedPureApplication)>,
    pending_pointer_matches: Vec<crate::kernel::PointerMatch>,
    pending_pointer_identities: Vec<(u64, crate::kernel::SharedPureApplication)>,
    registering_dependencies: bool,
    // Weight counts class members plus registered parent uses. Moving the
    // lighter side bounds both root depth and reindexing, including a class
    // with many application parents repeatedly joined to fresh singleton terms.
    class_links: ClassLinks,
    // Cache representative lookups under the current merge epoch. A new union
    // invalidates entries lazily, without a scan. Keys are shallow node IDs,
    // with at most one entry per node; semantic graph roots remain persistent.
    root_cache: RootLookupCache,
    int32_constants: PersistentMap<u64, i32>,
    uint64_constants: PersistentMap<u64, u64>,
    machine128_constants: PersistentMap<u64, u128>,
    // Integer zero/unit literals per class and the Integer operations that
    // use each class: the Integer counterpart of `int32_constants` and
    // `constant_uses` for the zero/unit identities.
    integer_identities: integer_identities::IntegerIdentities,
    // Interned `IntegerOperation::Observe(ty)` head nodes, keyed by node ID,
    // so `Observe(ty)(operand)` can fold a constant `0`/`1` operand on demand.
    integer_observe_heads: PersistentMap<u64, MachineIntegerType>,
    // Each interned match filed under its scrutinee's class, joined with its
    // taken arm once that class holds a constructor witness.
    constructor_matches: constructor_matches::ConstructorMatches,
    /// A typed creation identity witnessed in a word class. `None` records
    /// multiple identities: numeric equality alone cannot choose between them.
    thread_handles: PersistentMap<u64, Option<crate::kernel::ThreadHandleId>>,
    /// The bits of the constant an 8- or 16-bit class holds. A class has
    /// one width, so its bits name its value at either signedness.
    pub(super) narrow_constants: PersistentMap<u64, u32>,
    // Monotonic within one checked context; forks copy it and a restriction
    // starts a new graph. Queries read one flag.
    scalar_constant_conflict: bool,
    applications: PersistentMap<u64, RegisteredApplication>,
    uses: PersistentMap<u64, PersistentSet<u64>>,
    signatures: PersistentMap<Application, u64>,
}

impl TermClasses {
    pub(super) fn pointer_facts(&self, address: u64, key: &PointerFactKey) -> PointerFactBucket {
        crate::instrumentation::record_deterministic_work(1);
        self.pointer_facts
            .get(&self.root(address))
            .and_then(|facts| facts.get(key))
            .cloned()
            .unwrap_or_default()
    }

    pub(super) fn admit_pointer_fact(
        &mut self,
        address: u64,
        key: PointerFactKey,
        identity: (bool, usize),
        source: &Arc<dyn PointerFactSource>,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        let root = self.root(address);
        let mut keys = self.pointer_facts.get(&root).cloned().unwrap_or_default();
        let mut groups = keys.get(&key).cloned().unwrap_or_default();
        let group = match (&key, source.proposition()) {
            (
                PointerFactKey::FunctionContracts,
                crate::kernel::Proposition::Predicate { name, arguments },
            ) => function_contract_group(
                crate::kernel::FunctionContract::surface_name_from_predicate(name)
                    .expect("contract predicate"),
                &arguments[2..],
            ),
            _ => String::new(),
        };
        let bucket = groups.get(&group).cloned().unwrap_or_default();
        // Admission ordinals stay shallow even for facts with large C states.
        // They preserve deterministic search order across allocation layouts.
        if !bucket.contains_key(&identity) {
            // Payloads participate in union weighting, so a large class of
            // witnesses cannot be moved repeatedly by fresh singleton terms.
            self.class_links.set_weight(root, self.weight(root) + 1);
        }
        groups.insert(group, bucket.with_inserted(identity, source.clone()));
        keys.insert(key, groups);
        self.pointer_facts.insert(root, keys);
    }

    fn merge_pointer_facts(&mut self, moved: u64, kept: u64) {
        let Some(moved_facts) = self.pointer_facts.get(&moved).cloned() else {
            return;
        };
        let mut kept_facts = self.pointer_facts.get(&kept).cloned().unwrap_or_default();
        for (key, groups) in moved_facts.iter() {
            let mut kept_groups = kept_facts.get(key).cloned().unwrap_or_default();
            for (group, sources) in groups.iter() {
                let mut bucket = kept_groups.get(group).cloned().unwrap_or_default();
                for (identity, source) in sources.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    #[cfg(test)]
                    POINTER_FACT_MERGE_VISITS.with(|visits| visits.set(visits.get() + 1));
                    bucket.insert(*identity, source.clone());
                }
                kept_groups.insert(group.clone(), bucket);
            }
            kept_facts.insert(key.clone(), kept_groups);
        }
        self.pointer_facts.remove(&moved);
        self.pointer_facts.insert(kept, kept_facts);
    }
}

impl TermClasses {
    pub(super) fn merge_depth(&self) -> usize {
        self.history.as_ref().map_or(0, |node| node.depth)
    }

    /// The cursor belongs to an index stored in this graph. It cannot
    /// originate in a sibling, even if both forks assigned the same IDs.
    pub(super) fn merges_after(&self, depth: usize) -> Vec<TermClassMerge> {
        let mut merges = Vec::new();
        let mut cursor = self.history.as_deref();
        while let Some(node) = cursor.filter(|node| node.depth > depth) {
            crate::instrumentation::record_deterministic_work(1);
            merges.push(node.merge);
            cursor = node.parent.as_deref();
        }
        merges.reverse();
        merges
    }

    pub(super) fn address(&mut self, block: AddressBase, offset: AddressOffset) -> (u64, bool) {
        let (address, new, raw_offset) = self.address_without_shift(block.clone(), offset.clone());
        // Preserve the byte displacement as an operation on the complete
        // address. Flattening it into a block's affine coordinates can hide
        // the aliased base subexpression after a previous block merge.
        // One selected prefix suffices; do not recursively publish prefixes
        // or enumerate other addresses in the class.
        let shift = match offset.view() {
            OffsetView::Add(base, displacement) => displacement
                .as_const()
                .filter(|bytes| *bytes != 0)
                .map(|bytes| (base.clone(), bytes)),
            OffsetView::Constant(bytes) if bytes != 0 => Some((AddressOffset::constant(0), bytes)),
            _ => None,
        };
        if let Some((base, bytes)) = shift
            && !self
                .registered_address_shifts
                .contains(&(address, raw_offset))
        {
            let base = self.address_without_shift(block.clone(), base).0;
            let shifted = self.intern_application(Application::AddressShift(base, bytes));
            self.join(MergeRule::AddressDefinition, (address, shifted));
            if !self.numeric_shifts.contains_key(&address) {
                self.numeric_shifts = self.numeric_shifts.with_inserted(address, (base, bytes));
            }
            self.registered_address_shifts = self
                .registered_address_shifts
                .with_value((address, raw_offset));
        }
        if let OffsetView::Add(base, displacement) = offset.view()
            && displacement.as_const().is_none()
            && !self
                .registered_address_shifts
                .contains(&(address, raw_offset))
            && let Some(block_id) = self.load_blocks.get(&block).copied()
        {
            // Only a retained typed-read base needs this extra application:
            // ordinary affine coordinates already share offset congruence.
            // Query the selected prefix without creating unrelated addresses.
            let base_offset = self.intern(base);
            if let Some(base) = self
                .registered_addresses
                .get(&(block_id, base_offset))
                .copied()
                && self.pointer_value_witnesses.contains_key(&self.root(base))
            {
                let displacement = self.intern(displacement);
                let shifted =
                    self.intern_application(Application::AddressOffset(base, displacement));
                self.join(MergeRule::AddressDefinition, (address, shifted));
                self.registered_address_shifts = self
                    .registered_address_shifts
                    .with_value((address, raw_offset));
            }
        }
        (address, new)
    }

    /// A typed pointer read is an application of the complete address, not
    /// its affine block representative. Existing parent uses propagate late
    /// address merges without enumerating aliases or unrelated reads.
    pub(super) fn pointer_read(
        &mut self,
        retained_state: ReadKey,
        address: u64,
        kind: crate::kernel::LoadKind,
        value: u64,
        block: AddressBase,
    ) {
        let read = self.intern_read(retained_state, ReadResult::PointerAddress(kind), address);
        self.join(MergeRule::AddressDefinition, (value, read));
        self.retain_pointer_value_witness(self.root(value), block);
    }

    /// The integer address of a pointer, as `address(p)` and C pointer
    /// comparisons observe it. Equal pointers have equal integer addresses.
    /// Never the operand of a read: see `cell_address`.
    pub(super) fn read_address(&mut self, address: u64) -> u64 {
        let numeric = self.intern_application(Application::UInt64Address(address));
        // The numeric address of a displaced pointer is the base's plus the
        // displacement (modulo 2^64), so an address equality of two bases
        // relates the reads of one field of each. Defined once, on first read.
        if let Some((base, bytes)) = self.numeric_shifts.get(&address).copied() {
            self.numeric_shifts = self.numeric_shifts.without_key(&address);
            let numeric_base = self.read_address(base);
            let displacement = self.intern_node(Node::literal(
                crate::kernel::MachineIntegerType::UInt64,
                u128::from(bytes as u64),
            ));
            let sum = self.intern_application(Application::UInt64Binary(
                UInt64Binary::Add,
                numeric_base,
                displacement,
            ));
            self.join(MergeRule::CoordinateDefinition, (numeric, sum));
        }
        numeric
    }

    pub(super) fn numeric_address(&mut self, pointer: &Address) -> u64 {
        let address = self.address(pointer.base.clone(), pointer.offset.clone()).0;
        let numeric = self.read_address(address);
        self.retain_numeric_address(self.root(numeric), pointer.clone());
        numeric
    }

    fn retain_numeric_address(&mut self, root: u64, pointer: Address) {
        let displaced = |p: &Address| match p.offset.view() {
            OffsetView::Add(_, offset) => offset.as_const().is_some_and(|bytes| bytes != 0),
            OffsetView::Constant(bytes) => bytes != 0,
            _ => false,
        };
        if let Some(prior) = self.numeric_addresses.get(&root)
            && *prior != pointer
            && [prior, &pointer].map(|p| &p.base) == [&AddressBase::ExternalArgument; 2]
        {
            self.compared_addresses
                .push_back((prior.offset.clone(), pointer.offset.clone()));
        }
        if self
            .numeric_addresses
            .get(&root)
            .is_none_or(|prior| (displaced(&pointer), &pointer) > (displaced(prior), prior))
        {
            self.numeric_addresses.insert(root, pointer);
        }
    }

    pub(super) fn numeric_address_spelling(&mut self, pointer: &Address) -> Address {
        let numeric = self.numeric_address(pointer);
        self.numeric_addresses
            .get(&self.root(numeric))
            .expect("registered address")
            .clone()
    }

    fn retain_pointer_value_witness(&mut self, root: u64, block: AddressBase) {
        if let Some(other) = self.pointer_value_witnesses.get(&root) {
            if other != &block {
                self.pointer_value_merges.push_back((other.clone(), block));
            }
        } else {
            self.pointer_value_witnesses.insert(root, block);
        }
    }

    pub(super) fn take_pointer_value_merges(&mut self) -> imbl::Vector<(AddressBase, AddressBase)> {
        std::mem::take(&mut self.pointer_value_merges)
    }

    pub(super) fn take_pointer_address_merges(
        &mut self,
    ) -> imbl::Vector<(crate::kernel::Address, crate::kernel::Address)> {
        std::mem::take(&mut self.pointer_address_merges)
    }

    #[cfg(test)]
    pub(super) fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// A selected bound can name an address without constructing a pointer
    /// spelling. This query registers definitions only; it supplies no storage
    /// witness. Each query joins the current block representative, while owned
    /// native addresses retain the existing late-merge registration machinery.
    pub(super) fn index_address_query(
        &mut self,
        base: &Address,
        index: &crate::kernel::KernelTerm,
        width: u32,
        representative: AddressBase,
        delta: &AffineOffset,
    ) -> u64 {
        use crate::kernel::MachineOperandView as V;
        let base_address = self.address(base.base.clone(), base.offset.clone()).0;
        let base_offset = self.intern(&base.offset);
        let index_class = self.shared_int32_class(index);
        let displacement =
            self.intern_application(Application::Int32Scaled(index_class, i64::from(width)));
        let zero_base = matches!(base.offset.view(), OffsetView::Constant(0));
        let raw = if zero_base {
            displacement
        } else {
            self.intern_application(Application::Add(base_offset, displacement))
        };
        let affine = AffineOffset::of(&base.offset).and_then(|mut affine| {
            affine.add_atom(
                OffsetAtom::Int32(MachineAtom::from_operand(
                    MachineIntegerType::Int32,
                    V::Shared(index),
                )),
                i128::from(width),
            )?;
            Some(affine)
        });
        let normalized = affine
            .as_ref()
            .and_then(|a| self.intern_affine_offset(a))
            .unwrap_or(raw);
        self.register_pending_loads();
        self.join(MergeRule::OffsetDefinition, (raw, normalized));
        let block = *self
            .load_blocks
            .get(&base.base)
            .expect("registered base block");
        let address = self.intern_application(Application::Address(block, normalized));
        if let crate::kernel::assumptions::SignedConstantResolution::Known(value) =
            self.scalar_constant_of_class(index_class)
            && let bytes = i64::from(value as i32) * i64::from(width)
            && bytes != 0
        {
            let shifted = self.intern_application(Application::AddressShift(base_address, bytes));
            self.join(MergeRule::AddressDefinition, (address, shifted));
        }

        if !zero_base
            && self
                .pointer_value_witnesses
                .contains_key(&self.root(base_address))
        {
            let shifted =
                self.intern_application(Application::AddressOffset(base_address, displacement));
            self.join(MergeRule::AddressDefinition, (address, shifted));
        }
        if representative != base.base
            && let Some(delta_node) = self.intern_affine_offset(delta)
        {
            self.address(representative.clone(), AddressOffset::constant(0));
            let translated = self.intern_application(Application::Add(raw, delta_node));
            let normalized = affine
                .as_ref()
                .and_then(|a| a.checked_add(delta))
                .and_then(|a| self.intern_affine_offset(&a))
                .unwrap_or(translated);
            self.join(MergeRule::OffsetDefinition, (translated, normalized));
            let block = *self
                .load_blocks
                .get(&representative)
                .expect("registered representative");
            let canonical = self.intern_application(Application::Address(block, normalized));
            self.add_address_equality(address, canonical);
        }
        self.root(address)
    }

    fn address_without_shift(
        &mut self,
        block: AddressBase,
        offset: AddressOffset,
    ) -> (u64, bool, u64) {
        // Affine normalization is already trusted by pointer equality. Keep
        // the original syntax connected to its definitional normal form so
        // whole-offset premises and affine addresses share these applications.
        let raw = self.intern(&offset);
        if let Some(block_id) = self.load_blocks.get(&block)
            && let Some(id) = self.registered_addresses.get(&(*block_id, raw)).copied()
        {
            self.register_pending_loads();
            return (id, false, raw);
        }
        let operand = AffineOffset::of(&offset)
            .and_then(|value| self.intern_affine_offset(&value))
            .unwrap_or(raw);
        self.register_pending_loads();
        self.join(MergeRule::OffsetDefinition, (raw, operand));
        let next_block = self.load_blocks.len() as u64;
        let new_block = !self.load_blocks.contains_key(&block);
        let block_id = match self.load_blocks.get(&block) {
            Some(id) => *id,
            None => {
                self.address_blocks.insert(next_block, block.clone());
                self.load_blocks.insert(block.clone(), next_block);
                next_block
            }
        };
        let node = Node::App(Application::Address(block_id, operand));
        let new = !self.nodes.contains_key(&node);
        let id = self.intern_node(node);
        self.registered_addresses.insert((block_id, raw), id);
        let mut uses = self.address_uses.get(&block).cloned().unwrap_or_default();
        if !uses.contains_key(&id) {
            uses.insert(id, Arc::new(offset));
            self.address_uses.insert(block.clone(), uses);
        }
        if new_block && let AddressBase::Match(source) = &block {
            self.pending_pointer_matches.push(source.clone());
            self.register_pending_loads();
        }
        if new_block && let AddressBase::PureFunctionApplication(application) = block {
            // Give the call its zero-offset address once. Arguments may enqueue
            // nested calls; the shared dependency worklist drains them iteratively.
            let zero = if operand == self.intern(&AddressOffset::constant(0)) {
                id
            } else {
                self.address_without_shift(
                    AddressBase::PureFunctionApplication(application.clone()),
                    AddressOffset::constant(0),
                )
                .0
            };
            self.pending_pointer_calls.push((zero, application));
            self.register_pending_loads();
        }
        (id, new, raw)
    }

    /// Only original concrete address inputs carry storage evidence. Affine
    /// projections into a representative's coordinates must never mint it.
    pub(super) fn retain_storage_address(&mut self, id: u64, storage: &Address) {
        let root = self.root(id);
        let retained = match self.storage_addresses.get(&root) {
            None => Some(storage.clone()),
            Some(Some(previous)) if previous.base == storage.base => Some(previous.clone()),
            _ => None,
        };
        self.storage_addresses.insert(root, retained);
    }

    pub(super) fn storage_address(&self, id: u64) -> Option<Address> {
        self.storage_addresses
            .get(&self.root(id))
            .cloned()
            .flatten()
    }

    pub(super) fn retain_freed_address(&mut self, id: u64, freed: &Address) {
        self.freed_addresses.insert(self.root(id), freed.clone());
    }

    pub(super) fn freed_address(&self, id: u64) -> Option<&Address> {
        self.freed_addresses.get(&self.root(id))
    }

    fn merge_address_offsets(&mut self, moved: u64, kept: u64, pending: &mut PendingUnions) {
        let Some(moved_offsets) = self.offsets_by_address_block.get(&moved).cloned() else {
            return;
        };
        let mut kept_offsets = self
            .offsets_by_address_block
            .get(&kept)
            .cloned()
            .unwrap_or_default();
        for (block, offset) in moved_offsets.iter() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(previous) = kept_offsets.get(block) {
                pending.push(MergeRule::BaseCancellation, (*previous, *offset));
            } else {
                kept_offsets.insert(*block, *offset);
            }
        }
        self.offsets_by_address_block.remove(&moved);
        self.offsets_by_address_block.insert(kept, kept_offsets);
    }

    fn merge_storage_addresses(&mut self, moved: u64, kept: u64) {
        let merged = match (
            self.storage_addresses.get(&moved).cloned(),
            self.storage_addresses.get(&kept).cloned(),
        ) {
            (None, right) => right,
            (left, None) => left,
            (Some(Some(left)), Some(Some(right))) if left.base == right.base => Some(Some(right)),
            _ => Some(None),
        };
        if let Some(merged) = merged {
            self.storage_addresses.insert(kept, merged);
        }
        self.storage_addresses.remove(&moved);
    }

    pub(super) fn retain_additive_address(&mut self, id: u64, pointer: &Address) {
        if !matches!(pointer.offset.view(), OffsetView::Add(_, _)) {
            return;
        }
        let wide = Self::additive_offset_is_wide(&pointer.offset);
        let root = self.root(id);
        let mut spellings = self
            .additive_addresses
            .get(&root)
            .cloned()
            .unwrap_or_default();
        let selected = if wide {
            &mut spellings.1
        } else {
            &mut spellings.0
        };
        if selected
            .as_ref()
            .is_none_or(|prior| wide && Self::prefer_wide_address(pointer, prior))
        {
            *selected = Some(Arc::new(pointer.clone()));
            self.additive_addresses.insert(root, spellings);
        }
    }

    fn ends_in_wide_index(offset: &AddressOffset) -> bool {
        matches!(offset.view(),
            OffsetView::Add(_, right) if matches!(right.view(),
                OffsetView::Int64Scaled { unsigned: true, .. }))
    }

    // `(p + i) + j` and `p + (i + j)` both end in a wide index. The bounds of
    // the complete displacement are stated on `i + j`, which only the second
    // spelling retains. Prefer it whichever is registered first: translating
    // an address into its class's base makes the first. Both start at one
    // `p`: in `6 + k`, equal to `k + n`, the index is not the complete one.
    fn joins_wide_indexes(joined: &AddressOffset, split: &AddressOffset) -> bool {
        let (OffsetView::Add(start, _), OffsetView::Add(prefix, _)) = (joined.view(), split.view())
        else {
            return false;
        };
        Self::ends_in_wide_index(prefix)
            && matches!(prefix.view(), OffsetView::Add(prefix, _) if prefix == start)
    }

    // A wide supplier checks the final displacement in its uint64 coordinate.
    // Prefer that producer over a wide prefix followed by a signed displacement;
    // both denote the same checked address, but only the former retains the
    // native index on which the caller stated its window bounds.
    fn prefer_wide_offset(new: &AddressOffset, prior: &AddressOffset) -> bool {
        match (
            Self::ends_in_wide_index(new),
            Self::ends_in_wide_index(prior),
        ) {
            (true, true) => Self::joins_wide_indexes(new, prior),
            (new, prior) => new && !prior,
        }
    }

    // An external-buffer spelling retains the complete caller coordinate.
    // A captured batch cursor's symbolic base can hide a prefix displacement;
    // choose the checked external producer on a tie without searching aliases.
    fn prefer_wide_address(new: &Address, prior: &Address) -> bool {
        let outranks = |a: &Address, b: &Address| {
            matches!(a.base, AddressBase::ExternalArgument)
                && matches!(b.base, AddressBase::Symbolic(_))
        };
        if Self::ends_in_wide_index(&new.offset) == Self::ends_in_wide_index(&prior.offset) {
            if outranks(new, prior) {
                return true;
            }
            if outranks(prior, new) {
                return false;
            }
        }
        Self::prefer_wide_offset(&new.offset, &prior.offset)
    }

    fn additive_offset_is_wide(offset: &AddressOffset) -> bool {
        let mut pending = vec![offset];
        let mut wide = false;
        while let Some(offset) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match offset.view() {
                OffsetView::Add(left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
                OffsetView::Int64Scaled { .. } => {
                    wide = true;
                    break;
                }
                _ => {}
            }
        }
        wide
    }

    fn retain_additive_offset(&mut self, id: u64, offset: &AddressOffset) {
        if !matches!(offset.view(), OffsetView::Add(_, _)) {
            return;
        }
        let wide = Self::additive_offset_is_wide(offset);
        let root = self.root(id);
        let mut spellings = self
            .additive_offsets
            .get(&root)
            .cloned()
            .unwrap_or_default();
        let selected = if wide {
            &mut spellings.1
        } else {
            &mut spellings.0
        };
        if selected
            .as_ref()
            .is_none_or(|prior| wide && Self::prefer_wide_offset(offset, prior))
        {
            *selected = Some(Arc::new(offset.clone()));
            self.additive_offsets.insert(root, spellings);
        }
    }

    pub(super) fn additive_offset(
        &mut self,
        offset: &AddressOffset,
        wide: bool,
    ) -> Option<AddressOffset> {
        let id = self.intern(offset);
        let (narrow, wide_spelling) = self.additive_offsets.get(&self.root(id))?;
        (if wide {
            wide_spelling.as_ref()
        } else {
            narrow.as_ref().or(wide_spelling.as_ref())
        })
        .map(|offset| (**offset).clone())
    }

    fn merge_additive_spellings<T>(
        map: &mut AdditiveSpellings<T>,
        moved: u64,
        kept: u64,
        prefer_wide: fn(&T, &T) -> bool,
    ) {
        if let Some((narrow, wide)) = map.get(&moved).cloned() {
            let mut spellings = map.get(&kept).cloned().unwrap_or_default();
            if spellings.0.is_none() {
                spellings.0 = narrow;
            }
            if let Some(wide) = wide
                && spellings
                    .1
                    .as_ref()
                    .is_none_or(|prior| prefer_wide(&wide, prior))
            {
                spellings.1 = Some(wide);
            }
            map.insert(kept, spellings);
        }
        map.remove(&moved);
    }

    /// Whether any class retains a sum its members are equal to.
    pub(super) fn retains_sums(&self) -> bool {
        !self.additive_addresses.is_empty() || !self.additive_offsets.is_empty()
    }

    pub(super) fn additive_address(&self, id: u64) -> Option<Address> {
        self.additive_addresses
            .get(&self.root(id))
            .and_then(|(narrow, wide)| narrow.as_ref().or(wide.as_ref()))
            .map(|pointer| (**pointer).clone())
    }

    pub(super) fn wide_additive_address(&self, id: u64) -> Option<Address> {
        self.additive_addresses
            .get(&self.root(id))
            .and_then(|(_, wide)| wide.as_ref())
            .map(|pointer| (**pointer).clone())
    }

    pub(super) fn retain_alignment(&mut self, id: u64, alignment: u64, pointer: &Address) {
        let root = self.root(id);
        if self
            .alignment_witnesses
            .get(&root)
            .is_none_or(|(old, _)| *old < alignment)
        {
            self.alignment_witnesses
                .insert(root, (alignment, pointer.clone()));
        }
    }

    pub(super) fn alignment_witness(&self, id: u64) -> Option<(u64, Address)> {
        self.alignment_witnesses.get(&self.root(id)).cloned()
    }

    fn merge_alignment_witnesses(&mut self, moved: u64, kept: u64) {
        if let Some((alignment, pointer)) = self.alignment_witnesses.get(&moved).cloned() {
            self.retain_alignment(kept, alignment, &pointer);
        }
        self.alignment_witnesses.remove(&moved);
    }

    pub(super) fn footprint(&mut self, start: u64, end: u64) -> u64 {
        let id = self.intern_application(Application::Footprint(start, end));
        self.root(id)
    }

    pub(super) fn shift_addresses(
        &mut self,
        moved: &AddressBase,
        kept: &AddressBase,
        delta: &AffineOffset,
    ) {
        self.moved_blocks.insert(moved.clone(), kept.clone());
        if !self.affine_addresses_complete(moved) {
            self.mark_non_affine_block(kept.clone());
        }
        let Some(uses) = self.address_uses.get(moved).cloned() else {
            return;
        };
        let Some(delta) = delta.to_offset_term() else {
            // The affine block relation remains valid, but its displacement
            // has no bounded spelling in this term fragment. Do not let a
            // consumer turn incomplete address registrations into a denial.
            return;
        };
        self.address_uses.remove(moved);
        for (id, offset) in uses.iter() {
            crate::instrumentation::record_deterministic_work(1);
            let translated = AddressOffset::raw_add((**offset).clone(), delta.clone());
            let (new, _) = self.address(kept.clone(), translated);
            self.join(MergeRule::AddressEquality, (*id, new));
        }
    }

    /// Checked pointer premises join address applications in the same closure
    /// that propagates whole-offset equality. No adjacency search is retained.
    pub(super) fn add_address_equality(&mut self, left: u64, right: u64) -> bool {
        debug_assert!(self.address_nodes.contains(&left));
        debug_assert!(self.address_nodes.contains(&right));
        self.join(MergeRule::AddressEquality, (left, right))
    }

    pub(super) fn class_root(&self, id: u64) -> u64 {
        self.root(id)
    }

    pub(super) fn has_scalar_constant_conflict(&self) -> bool {
        self.scalar_constant_conflict
    }

    /// Whether a query can find two offsets equal that differ in spelling: a
    /// merge exists, or a defined byte product joins its byte offset to its
    /// element offset as soon as the query registers that node.
    pub(super) fn has_equivalences(&self) -> bool {
        self.class_links.has_parents() || !self.defined_byte_products.is_empty()
    }

    /// A non-affine offset equality can add suppliers not represented by an
    /// affine interval tree. Report unknown only for address blocks reached by
    /// that equality's registered parent dependencies. No class/frame walk.
    pub(super) fn affine_addresses_complete(&self, block: &AddressBase) -> bool {
        !self.non_affine_address_blocks.contains(block)
    }

    /// Mark a block, and each block it has since moved into. A marked block's
    /// successors are already marked.
    fn mark_non_affine_block(&mut self, mut block: AddressBase) {
        while !self.non_affine_address_blocks.contains(&block) {
            crate::instrumentation::record_deterministic_work(1);
            self.non_affine_address_blocks =
                self.non_affine_address_blocks.with_value(block.clone());
            let Some(kept) = self.moved_blocks.get(&block).cloned() else {
                return;
            };
            block = kept;
        }
    }

    /// Install completeness edges backwards from an address on first use.
    /// Congruence tracks every application, but an alias of a scrutinee
    /// should not invalidate all its matches just to answer an address
    /// index question. Each selected edge is visited once. A previously
    /// dirty child invalidates a newly selected parent immediately.
    fn watch_affine_applications(&mut self, mut pending: Vec<u64>) {
        while let Some(id) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let class = self.root(id);
            if self.non_affine_classes.contains(&class) {
                continue;
            }
            let application = *self
                .written_application(id)
                .expect("registered application");
            for child in application.operands() {
                if !self.watch_affine_operand(id, class, child, &mut pending) {
                    break;
                }
            }
        }
    }

    /// Whether an application on this operand has a value its spelling's affine
    /// coordinate does not describe. The operand is as written, not its class.
    fn is_non_affine_operand(&self, operand: u64) -> bool {
        self.non_affine_classes.contains(&self.root(operand))
            && !self.literal_offsets.contains(&operand)
    }

    /// Record one demanded edge. Only an older subtree needs a separate
    /// traversal. A literal offset needs no edge: `k == 0` puts `4 * k` in the
    /// class of offset 0, which says nothing of another block's offset 0.
    fn watch_affine_operand(
        &mut self,
        id: u64,
        class: u64,
        operand: u64,
        pending: &mut Vec<u64>,
    ) -> bool {
        if self.literal_offsets.contains(&operand) {
            return true;
        }
        let root = self.root(operand);
        if self.non_affine_classes.contains(&root) {
            self.mark_non_affine(class);
            return false;
        }
        let uses = self.affine_uses.get(&root).cloned().unwrap_or_else(|| {
            if let Some(children) = self.affine_applications.get(&root) {
                pending.extend(children.iter().copied());
            }
            PersistentSet::default()
        });
        self.affine_uses.insert(root, uses.with_value(id));
        true
    }

    /// A definition can attach a new spelling to an already watched
    /// class. Activate only the side which has no completeness edges yet.
    fn watch_affine_definition(&mut self, a: u64, b: u64) {
        let root = match (
            self.affine_uses.contains_key(&a),
            self.affine_uses.contains_key(&b),
        ) {
            (true, false) => b,
            (false, true) => a,
            _ => return,
        };
        if !self.non_affine_classes.contains(&root) {
            self.affine_uses.insert(root, PersistentSet::default());
            if let Some(children) = self.affine_applications.get(&root) {
                self.watch_affine_applications(children.iter().copied().collect());
            }
        }
    }

    fn mark_non_affine(&mut self, id: u64) {
        let mut pending = vec![id];
        while let Some(id) = pending.pop() {
            let root = self.root(id);
            if self.non_affine_classes.contains(&root) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            self.non_affine_classes = self.non_affine_classes.with_value(root);
            let applications = self
                .affine_applications
                .get(&root)
                .cloned()
                .unwrap_or_default();
            self.affine_applications.remove(&root);
            for id in applications.iter() {
                crate::instrumentation::record_deterministic_work(1);
                let application = *self.written_application(*id).expect("application");
                if let Application::Address(block, _) = application {
                    let block = self.address_blocks.get(&block).expect("address block");
                    self.mark_non_affine_block(block.clone());
                }
                // Remove already-affected parents from the completeness-use
                // index. A later fork must not revisit them just because one
                // previously unrelated operand learns its first alias.
                for operand in application.operands() {
                    let operand = self.root(operand);
                    if let Some(uses) = self.affine_uses.get(&operand) {
                        let uses = uses.without_value(id);
                        self.affine_uses.insert(operand, uses);
                    }
                }
            }
            if let Some(uses) = self.affine_uses.get(&root) {
                pending.extend(uses.iter().copied());
                self.affine_uses.remove(&root);
            }
        }
    }

    fn merge_affine_applications(&mut self, moved: u64, kept: u64) {
        // Only clean classes retain these sets. Each moved application/use is
        // already charged to the graph's smaller-side union weight.
        for map in [&mut self.affine_applications, &mut self.affine_uses] {
            if let Some(moved_set) = map.get(&moved).cloned() {
                let mut kept_set = map.get(&kept).cloned().unwrap_or_default();
                for id in moved_set.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    kept_set = kept_set.with_value(*id);
                }
                map.remove(&moved);
                map.insert(kept, kept_set);
            }
        }
    }

    /// Register the mathematical offset directly. Internal normalization uses
    /// retained atom identities; structural spelling order belongs to output.
    /// Keep the same representable coefficient domain as `to_offset_term`.
    fn intern_affine_offset(&mut self, offset: &AffineOffset) -> Option<u64> {
        let constant = i64::try_from(offset.constant).ok()?;
        let mut result = self.intern_node(Node::Constant(constant));
        let mut empty = constant == 0;
        for (atom, coefficient) in &offset.terms {
            crate::instrumentation::record_deterministic_work(1);
            let coefficient = i64::try_from(*coefficient).ok()?;
            let node = match atom {
                OffsetAtom::Variable(variable) if coefficient == 1 => Node::Variable(*variable),
                OffsetAtom::Variable(_) => return None,
                OffsetAtom::Int32(atom) => {
                    let value =
                        self.intern_shared_machine(atom.0.arithmetic_root(), CarrierWidth::Bits32);
                    if coefficient == 1 {
                        let id = self.intern_application(Application::Int32Scaled(value, 1));
                        self.register_byte_product_node(&atom.0, id);
                        result = if empty {
                            id
                        } else {
                            self.intern_application(Application::Add(result, id))
                        };
                        empty = false;
                        continue;
                    }
                    Node::App(Application::Int32Scaled(value, coefficient))
                }
                OffsetAtom::Int64 { value, unsigned } => {
                    let value =
                        self.intern_shared_machine(value.0.arithmetic_root(), CarrierWidth::Bits64);
                    Node::App(Application::Int64Scaled(value, coefficient, *unsigned))
                }
            };
            let addend = self.intern_node(node);
            result = if empty {
                addend
            } else {
                self.intern_application(Application::Add(result, addend))
            };
            empty = false;
        }
        Some(result)
    }

    fn intern(&mut self, term: &AddressOffset) -> u64 {
        enum Work<'a> {
            Term(&'a AddressOffset),
            Add,
        }
        let mut pending = vec![Work::Term(term)];
        let mut values = Vec::new();
        let mut byte_products = Vec::new();
        while let Some(work) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let node = match work {
                Work::Add => {
                    let right = values.pop().expect("right offset");
                    let left = values.pop().expect("left offset");
                    Node::App(Application::Add(left, right))
                }
                Work::Term(term) => match term.view() {
                    OffsetView::Constant(value) => Node::Constant(value),
                    OffsetView::Variable(variable) => Node::Variable(variable),
                    OffsetView::Add(left, right) => {
                        pending.push(Work::Add);
                        pending.push(Work::Term(right));
                        pending.push(Work::Term(left));
                        continue;
                    }
                    OffsetView::Int32Scaled { index, byte_width } => {
                        let node = Node::App(Application::Int32Scaled(
                            self.intern_shared_machine(
                                index.arithmetic_root(),
                                CarrierWidth::Bits32,
                            ),
                            byte_width,
                        ));
                        if byte_width == 1 {
                            let id = self.intern_node(node);
                            byte_products.push((index, id));
                            values.push(id);
                            continue;
                        }
                        node
                    }
                    OffsetView::Int64Scaled {
                        index,
                        byte_width,
                        unsigned,
                    } => Node::App(Application::Int64Scaled(
                        self.intern_shared_machine(index.arithmetic_root(), CarrierWidth::Bits64),
                        byte_width,
                        unsigned,
                    )),
                },
            };
            let id = self.intern_node(node);
            values.push(id);
        }
        for (value, id) in byte_products {
            self.register_byte_product_node(&value, id);
        }
        values.pop().expect("offset term")
    }

    /// File the byte-offset node `Int32Scaled { x * K, 1 }` under its
    /// product's identity, and join it to element `x` at stride `K` when the
    /// product is already known not to wrap. One keyed lookup; any other
    /// value is left alone.
    fn register_byte_product_node(
        &mut self,
        value: &crate::kernel::SharedMachineIntegerTerm,
        id: u64,
    ) {
        let Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, factors)) =
            value.operand_view().binary()
        else {
            return;
        };
        if byte_product_stride(factors).is_none() {
            return;
        }
        let product = value.arithmetic_root();
        let key = product.id();
        if self.byte_product_nodes.get(&key).is_none() {
            self.byte_product_nodes.insert(key, (product.clone(), id));
        }
        if let Some((_, index, stride)) = self.defined_byte_products.get(&key).cloned() {
            let element = self.intern(&AddressOffset::int32_scaled(index, stride));
            self.join(MergeRule::DefinedProduct, (id, element));
        }
    }

    /// Admit that the `int32` product `value`, `index * stride`, does not
    /// wrap: its byte offset and element `index` at `stride` are one exact
    /// offset. A byte-offset node already registered for the product is joined
    /// now; one registered later joins when it is registered. Nothing is
    /// interned unless that node exists.
    pub(super) fn admit_defined_byte_product(
        &mut self,
        value: &crate::kernel::SharedMachineIntegerTerm,
        index: crate::kernel::SharedMachineIntegerTerm,
        stride: i64,
    ) {
        let product = value.arithmetic_root();
        let key = product.id();
        self.defined_byte_products
            .insert(key, (product.clone(), index.clone(), stride));
        if let Some(&(_, node)) = self.byte_product_nodes.get(&key) {
            let element = self.intern(&AddressOffset::int32_scaled(index, stride));
            self.join(MergeRule::DefinedProduct, (node, element));
        }
    }

    fn apply(&mut self, function: u64, argument: u64) -> u64 {
        self.intern_application(Application::Apply(function, argument))
    }

    fn intern_application(&mut self, application: Application) -> u64 {
        self.intern_node(Node::App(application))
    }

    fn intern_node(&mut self, node: Node) -> u64 {
        if let Some(id) = self.nodes.get(&node).copied() {
            self.enqueue_scalar_read(id, &node);
            return id;
        }
        let id = self.nodes.len() as u64;
        match &node {
            Node::TypeConstructor(_, arity) | Node::AlgebraicConstructor(_, _, arity) => {
                self.constructor_heads.insert(id, *arity);
            }
            Node::PointerConstructor { wide } => {
                self.constructor_heads.insert(id, 3 + usize::from(*wide));
            }
            Node::Constant(_) => {
                self.literal_offsets = self.literal_offsets.with_value(id);
            }
            // Only a transparent field type tag can be stripped by
            // injectivity. An observation of an input may lose information.
            Node::ArgumentTag(
                congruence::ArgumentTag::Value(_)
                | congruence::ArgumentTag::Algebraic
                | congruence::ArgumentTag::Integer,
            ) => self.argument_tags = self.argument_tags.with_value(id),
            _ => {}
        }
        let application = match &node {
            Node::App(app @ Application::Address(block, offset)) => {
                self.address_nodes = self.address_nodes.with_value(id);
                self.offsets_by_address_block
                    .insert(id, PersistentMap::default().with_inserted(*block, *offset));
                let root = self.root(*offset);
                let mut addresses = self
                    .addresses_by_offset
                    .get(&root)
                    .cloned()
                    .unwrap_or_default();
                if !addresses.contains_key(block) {
                    addresses.insert(*block, id);
                    self.addresses_by_offset.insert(root, addresses);
                }
                Some(*app)
            }
            Node::App(app @ (Application::AddressShift(..) | Application::AddressOffset(..))) => {
                self.address_nodes = self.address_nodes.with_value(id);
                Some(*app)
            }
            Node::App(app) => Some(*app),
            Node::Bits(CarrierWidth::Bits32, value) => {
                if let Some(variable) = value.operand_view().variable() {
                    self.register_scalar_variable(id, *variable);
                }
                if let Some(value) = value.operand_view().word32_constant() {
                    self.int32_constants.insert(id, value as i32);
                }
                None
            }
            Node::Bits(CarrierWidth::Bits8 | CarrierWidth::Bits16, atom) => {
                if let Some((
                    crate::kernel::MachineIntegerType::Int8
                    | crate::kernel::MachineIntegerType::UInt8
                    | crate::kernel::MachineIntegerType::Int16
                    | crate::kernel::MachineIntegerType::UInt16
                    | crate::kernel::MachineIntegerType::Int128
                    | crate::kernel::MachineIntegerType::UInt128,
                    bits,
                )) = atom.operand_view().written_literal_bits()
                {
                    self.narrow_constants.insert(id, bits as u32);
                }
                None
            }
            Node::Bits(CarrierWidth::Bits64, value) => {
                if let Some(handle) = value.operand_view().thread_handle() {
                    self.thread_handles.insert(id, Some(handle));
                }
                let literal = match value.operand_view().written_literal_bits() {
                    Some((MachineIntegerType::Int64 | MachineIntegerType::UInt64, bits)) => {
                        Some(bits as u64)
                    }
                    _ => None,
                };
                if let Some(value) = literal {
                    self.uint64_constants.insert(id, value);
                }
                None
            }
            Node::Bits(CarrierWidth::Bits128, atom) => {
                if let Some((MachineIntegerType::Int128 | MachineIntegerType::UInt128, bits)) =
                    atom.operand_view().written_literal_bits()
                {
                    self.machine128_constants.insert(id, bits);
                }
                None
            }
            _ => None,
        };
        self.enqueue_scalar_read(id, &node);
        self.retain_machine_head(id, &node);
        if let Node::IntegerOperation(IntegerOperation::Observe(ty)) = &node {
            self.integer_observe_heads.insert(id, *ty);
        }
        #[cfg(test)]
        self.sorts.record(id, &node);
        self.nodes.insert(node, id);
        if let Some(application) = application {
            self.register_application(id, application);
        }
        id
    }

    fn register_pending_loads(&mut self) {
        if self.registering_dependencies {
            return;
        }
        self.registering_dependencies = true;
        loop {
            if let Some(source) = self.pending_pointer_matches.pop() {
                // Tie the complete value to the binder once, even when its
                // first use was an offset or just the address of a read.
                // Nested producers join this same dependency worklist.
                crate::instrumentation::record_deterministic_work(1);
                let binder = self.intern_binder(source.term());
                let value = self.intern_pointer_argument(&source.pointer());
                self.join(MergeRule::PointerMatchDefinition, (value, binder));
                continue;
            }
            if let Some((value, application)) = self.pending_pointer_calls.pop() {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(root) = application.integer_address_root() {
                    // Decode only numeric coordinates. In particular, do not
                    // merge the address node with a word or a pointer value.
                    // The existing dependency worklist also handles nested
                    // casts without recursively registering their states.
                    let numeric = self.read_address(value);
                    let bits = self.intern_shared_machine(root, CarrierWidth::Bits64);
                    self.join(MergeRule::CoordinateDefinition, (numeric, bits));
                    continue;
                }
                let call = self.project_pointer_call(
                    &application,
                    congruence::ArgumentTag::PointerCallAddress,
                );
                self.join(MergeRule::AddressDefinition, (value, call));
                self.retain_pointer_value_witness(
                    self.root(value),
                    AddressBase::PureFunctionApplication(application),
                );
                continue;
            }
            if let Some((identity, application)) = self.pending_pointer_identities.pop() {
                crate::instrumentation::record_deterministic_work(1);
                let value = self.intern_pointer_call_identity(&application);
                self.join(MergeRule::PointerCallDefinition, (identity, value));
                continue;
            }
            // R-mem at 32 bits: a `uint32` read is σ of its cell's `int32`
            // read, whose own registration makes it the cell's word load
            // application. One read interned, one σ node, one union.
            if let Some((unsigned, point, pointer)) = self.pending_unsigned_word_reads.pop() {
                crate::instrumentation::record_deterministic_work(1);
                let kind = crate::kernel::LoadKind::Int32;
                let signed = crate::kernel::eval::select_exact_scalar_cell(
                    &point,
                    &pointer,
                    kind,
                    kind.byte_width(),
                );
                let signed = self.intern_selected_read(&signed.written_read(kind));
                let cast = self.intern_application(Application::Int32Unary(
                    Int32Unary::Cast(
                        crate::kernel::MachineIntegerType::Int32,
                        crate::kernel::MachineIntegerType::UInt32,
                    ),
                    signed,
                ));
                self.join(MergeRule::ReadTransport, (unsigned, cast));
                continue;
            }
            // R-mem at 8, 16 and 128 bits: a signed read is the sign cast
            // of its cell's unsigned read at the same read key. One read
            // interned, one cast node, one union.
            if let Some((signed, point, pointer, kind)) = self.pending_signed_reads.pop() {
                use crate::kernel::{CarrierWidth as W, LoadKind as K, MachineIntegerType as M};
                crate::instrumentation::record_deterministic_work(1);
                let (unsigned_kind, from, to, width, bytes) = match kind {
                    K::Int8 => (K::UInt8, M::UInt8, M::Int8, W::Bits8, 1),
                    K::Int16 => (K::UInt16, M::UInt16, M::Int16, W::Bits16, 2),
                    K::Int128 => (K::UInt128, M::UInt128, M::Int128, W::Bits128, 16),
                    _ => unreachable!("only signed 8-, 16- and 128-bit reads are queued"),
                };
                let unsigned = crate::kernel::eval::select_exact_scalar_cell(
                    &point,
                    &pointer,
                    unsigned_kind,
                    bytes,
                );
                let unsigned = self.intern_selected_read(&unsigned.written_read(unsigned_kind));
                let cast = if width == W::Bits128 {
                    // The cast node a written `(__int128) u` interns: the
                    // applied generic conversion at 128 bits.
                    let head = self.intern_node(Node::MachineUnary(
                        crate::kernel::BitvectorUnaryOp::Cast {
                            spelling: crate::kernel::MachineCastSpelling::Generic,
                            from,
                            to,
                        },
                        W::Bits128,
                    ));
                    self.apply(head, unsigned)
                } else {
                    self.narrow_cast_node(from, to, unsigned, false)
                };
                self.join(MergeRule::ReadTransport, (signed, cast));
                continue;
            }
            if let Some(pair) = self.pending_parameter_reads.pop() {
                self.join(MergeRule::ReadTransport, pair);
                continue;
            }
            let Some((id, point, pointer, kind)) = self.pending_scalar_reads.pop() else {
                break;
            };
            self.register_scalar_read(id, point, pointer, kind);
        }
        self.registering_dependencies = false;
        self.fire_queued_constructor_matches();
    }

    pub(super) fn record_wide_equation_endpoint(&mut self, id: u64, term: MachineAtom) {
        let mut endpoints = self.stated_endpoints_of_class(id);
        if !endpoints.words.contains(&term) {
            endpoints.words = endpoints.words.with_value(term);
            let root = self.root(id);
            Arc::make_mut(&mut self.stated)
                .endpoints
                .insert(root, endpoints);
        }
    }

    pub(super) fn record_stated_pointer(&mut self, id: u64, pointer: Address) {
        let mut endpoints = self.stated_endpoints_of_class(id);
        if !endpoints.pointers.contains(&pointer) {
            endpoints.pointers = endpoints.pointers.with_value(pointer);
            let root = self.root(id);
            Arc::make_mut(&mut self.stated)
                .endpoints
                .insert(root, endpoints);
        }
    }

    pub(super) fn record_indexed_from(&mut self, root: &Address, pointer: &Address) {
        let mut pointers = self.indexed_from(root).cloned().unwrap_or_default();
        if !pointers.contains(pointer) {
            pointers = pointers.with_value(pointer.clone());
            Arc::make_mut(&mut self.stated)
                .indexed_from
                .insert(root.clone(), pointers);
        }
    }

    /// The endpoints computed from `root` by an index.
    pub(super) fn indexed_from(&self, root: &Address) -> Option<&PersistentSet<Address>> {
        self.stated.indexed_from.get(root)
    }

    pub(super) fn has_indexed_endpoints(&self) -> bool {
        !self.stated.indexed_from.is_empty()
    }

    pub(super) fn has_stated_endpoints(&self) -> bool {
        !self.stated.endpoints.is_empty()
    }

    /// The starts of padded objects `objects` holds that were not filed when
    /// this was last asked, or changed since. Visits the changes alone.
    pub(super) fn padded_starts_to_file(&mut self, objects: &PaddedObjectMap) -> Vec<Address> {
        if self.stated.padded.diff(objects).next().is_none() {
            return Vec::new();
        }
        let entering = padded_starts_entering(&self.stated.padded, objects)
            .cloned()
            .collect();
        Arc::make_mut(&mut self.stated).padded = objects.clone();
        entering
    }

    pub(super) fn stated_endpoints_of_class(&self, id: u64) -> StatedEndpoints {
        self.stated
            .endpoints
            .get(&self.root(id))
            .cloned()
            .unwrap_or_default()
    }

    fn merge_stated_endpoints(&mut self, moved: u64, kept: u64) {
        let Some(moved_endpoints) = self.stated.endpoints.get(&moved).cloned() else {
            return;
        };
        let endpoints = &mut Arc::make_mut(&mut self.stated).endpoints;
        endpoints.remove(&moved);
        let kept_endpoints = endpoints.get(&kept).cloned().unwrap_or_default();
        let merged = StatedEndpoints {
            words: union_into_larger(moved_endpoints.words, kept_endpoints.words),
            pointers: union_into_larger(moved_endpoints.pointers, kept_endpoints.pointers),
        };
        endpoints.insert(kept, merged);
    }

    pub(super) fn thread_handle_of_class(&self, id: u64) -> Option<crate::kernel::ThreadHandleId> {
        let root = self.root(id);
        if self.scalar_conflicts.contains(&root) {
            return None;
        }
        self.thread_handles.get(&root).copied().flatten()
    }

    pub(super) fn machine_classes<const N: usize>(
        &mut self,
        width: CarrierWidth,
        operands: [crate::kernel::MachineOperandView<'_>; N],
    ) -> [u64; N] {
        let ids = operands.map(|operand| self.intern_machine_operand(operand, width));
        self.register_pending_loads();
        ids
    }

    pub(super) fn uint64_constant_of_class(&self, id: u64) -> Option<u64> {
        let root = self.root(id);
        if self.scalar_conflicts.contains(&root) {
            return None;
        }
        self.uint64_constants.get(&root).copied()
    }

    pub(super) fn add_machine_equality(
        &mut self,
        width: CarrierWidth,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> bool {
        let [left, right] = self.machine_classes(width, operands);
        left != right && self.join(MergeRule::MachineEquality, (left, right))
    }

    pub(super) fn scalar_class_root(&self, id: u64) -> u64 {
        self.root(id)
    }

    pub(super) fn shared_int32_class(&mut self, term: &crate::kernel::KernelTerm) -> u64 {
        let node = self.intern_shared_machine(term, CarrierWidth::Bits32);
        self.register_pending_loads();
        self.root(node)
    }

    /// Only ordinary variables and word literals have no graph operands.
    /// Registered variables must follow their read before testing membership.
    fn scalar_atom(term: crate::kernel::MachineOperandView<'_>) -> Option<Node> {
        if let Some(bits) = term.written_word32() {
            return Some(Node::literal(MachineIntegerType::Int32, u128::from(bits)));
        }
        let name = term.variable()?;
        if crate::kernel::is_load_variable(name) {
            return None;
        }
        let root = crate::kernel::KernelTerm::variable(
            crate::kernel::KernelType::Program(MachineIntegerType::Int32.program_type()),
            *name,
        );
        Some(Node::Bits(
            CarrierWidth::Bits32,
            MachineAtom::from_numeric_operand(
                MachineIntegerType::Int32,
                crate::kernel::MachineOperandView::Shared(&root),
            ),
        ))
    }

    pub(super) fn existing_scalar_atom(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<Option<u64>> {
        let atom = Self::scalar_atom(term)?;
        Some(self.nodes.get(&atom).copied())
    }

    pub(super) fn signed_int32_interval(&self, node: u64) -> Option<(i64, i64)> {
        self.signed_int32_intervals
            .get(&self.root(node))
            .copied()
            .filter(|(lower, upper)| lower <= upper)
    }

    fn retain_signed_int32_interval(
        &mut self,
        term: crate::kernel::MachineOperandView<'_>,
        lower: i64,
        upper: i64,
    ) {
        let node = self.intern_machine_operand(term, CarrierWidth::Bits32);
        self.register_pending_loads();
        let root = self.root(node);
        let previous = self
            .signed_int32_intervals
            .get(&root)
            .copied()
            .unwrap_or((i64::from(i32::MIN), i64::from(i32::MAX)));
        self.signed_int32_intervals
            .insert(root, (previous.0.max(lower), previous.1.min(upper)));
        crate::instrumentation::record_deterministic_work(1);
    }

    /// Without scalar equality inputs, an unknown folding-only application cannot
    /// create a new interval. Reuse its existing node when present;
    /// avoid registering fresh arithmetic just to discover that it is unbound.
    pub(super) fn existing_scalar_interval_node(
        &self,
        root: &crate::kernel::KernelTerm,
    ) -> Option<Option<u64>> {
        use crate::kernel::{MachineCastSpelling, MachineOperandView};
        let term = MachineOperandView::Shared(root);
        if let Some(existing) = self.existing_scalar_atom(term) {
            return Some(existing);
        }
        if term.word32_constant().is_some() {
            return None;
        }
        let unary = if let Some((format, _, value)) = term.unary()
            && format.bits() == 32
        {
            Some((Int32Unary::Not, value))
        } else if let Some((MachineCastSpelling::Generic, source, destination, value)) = term.cast()
            && source.bits() <= 32
            && destination.bits() <= 32
        {
            Some((Int32Unary::Cast(source, destination), value))
        } else {
            None
        };
        if let Some((op, operand)) = unary {
            let operand = self.existing_scalar_atom(operand)?;
            return Some(operand.and_then(|operand| {
                self.nodes
                    .get(&Node::App(Application::Int32Unary(op, operand)))
                    .copied()
            }));
        }
        let (format, op, [left, right]) = term.binary()?;
        if format.bits() != 32
            || matches!(op, MachineBinaryOp::Add | MachineBinaryOp::BitwiseXor)
            || (format == MachineIntegerType::UInt32
                && matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::Remainder))
        {
            return None;
        }
        let op = Int32Binary::other(format, op);
        let left = self.existing_scalar_atom(left)?;
        let right = self.existing_scalar_atom(right)?;
        Some(left.zip(right).and_then(|(left, right)| {
            self.nodes
                .get(&Node::App(Application::Int32Binary(op, left, right)))
                .copied()
        }))
    }

    pub(super) fn existing_int32_atom_equality(
        &self,
        [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> Option<bool> {
        let left = Self::scalar_atom(left)?;
        let right = Self::scalar_atom(right)?;
        if left == right {
            return Some(true);
        }
        // Two opaque endpoints cannot introduce one another. An application
        // can, however, introduce an operand and prove itself equal to it
        // (for example, a wide cast round trip). Do not reject its missing
        // opaque endpoint before registering that explicit expression.
        for atom in [&left, &right] {
            if let Node::Bits(CarrierWidth::Bits32, value) = atom
                && value.operand_view().written_word32().is_none()
                && !self.nodes.contains_key(atom)
            {
                return Some(false);
            }
        }
        // Predicate signatures can register distinct atoms without joining them.
        if !self.has_equivalences() {
            return Some(false);
        }
        Some(match (self.nodes.get(&left), self.nodes.get(&right)) {
            (Some(left), Some(right)) => {
                left == right
                    || ((self.class_links.parent(*left).is_some()
                        || self.class_links.parent(*right).is_some())
                        && self.root(*left) == self.root(*right))
            }
            _ => false,
        })
    }

    /// Retain a root-local word identity established by the comparison form.
    /// Keeping its result makes a later shared prefix reuse the earlier step.
    pub(super) fn add_shared_word_identity(
        &mut self,
        left: &crate::kernel::KernelTerm,
        right: &crate::kernel::KernelTerm,
    ) -> bool {
        let left = self.shared_int32_class(left);
        let right = self.shared_int32_class(right);
        left != right && self.join(MergeRule::WordIdentity, (left, right))
    }

    fn root(&self, mut id: u64) -> u64 {
        let original = id;
        let epoch = self.history.as_ref().map_or(0, |history| history.depth);
        if let Some((cached_epoch, root)) = self.root_cache.0.borrow().get(&id).copied()
            && cached_epoch == epoch
        {
            return root;
        }
        loop {
            crate::instrumentation::record_deterministic_work(1);
            match self.class_links.parent(id) {
                Some(parent) => id = parent,
                None => break,
            }
        }
        self.root_cache.0.borrow_mut().insert(original, (epoch, id));
        id
    }

    pub(super) fn are_equal(&mut self, left: &AddressOffset, right: &AddressOffset) -> bool {
        let left = self.intern(left);
        let right = self.intern(right);
        self.register_pending_loads();
        self.root(left) == self.root(right)
    }

    pub(super) fn add_equality(&mut self, left: &AddressOffset, right: &AddressOffset) -> bool {
        let left_id = self.intern(left);
        let right_id = self.intern(right);
        self.retain_additive_offset(left_id, left);
        self.retain_additive_offset(right_id, right);
        // Two pointers with nothing added become one class.
        if [left, right].map(freed_places::is_sum) != [false; 2] {
            self.relate_places(left, right);
        }
        self.register_pending_loads();
        self.join(MergeRule::OffsetEquality, (left_id, right_id))
    }

    fn weight(&self, id: u64) -> usize {
        self.class_links.weight(id)
    }

    fn register_constant_use(&mut self, root: u64, id: u64) {
        let uses = self.constant_uses.get(&root).cloned().unwrap_or_default();
        self.constant_uses.insert(root, uses.with_value(id));
    }

    fn written_application(&self, id: u64) -> Option<&Application> {
        self.applications.get(&id).map(|record| &record.written)
    }

    /// The sole first visit, including a delayed read attached to a scalar
    /// that already has an ID. Install dependencies exactly once.
    fn register_application(&mut self, id: u64, application: Application) {
        debug_assert!(!self.applications.contains_key(&id));
        let record = RegisteredApplication {
            written: application,
            signature: application.signature(self),
        };
        self.applications.insert(id, record);
        let class = self.root(id);
        // Conditions and footprint predicates are boolean observations,
        // never address operands. Their congruence uses remain in `uses`.
        let affine = !matches!(
            application,
            Application::Condition(..) | Application::Footprint(..)
        ) && !self.non_affine_classes.contains(&class);
        if affine {
            let applications = self
                .affine_applications
                .get(&class)
                .cloned()
                .unwrap_or_default();
            self.affine_applications
                .insert(class, applications.with_value(id));
            if self.address_nodes.contains(&id) && !self.affine_uses.contains_key(&class) {
                self.affine_uses.insert(class, PersistentSet::default());
            }
        }
        let mut watch = affine && self.affine_uses.contains_key(&class);
        let mut dependencies = Vec::new();
        for operand in application.operands() {
            let root = self.root(operand);
            if watch {
                watch = self.watch_affine_operand(id, class, operand, &mut dependencies);
            }
            if matches!(
                application,
                Application::Add(..)
                    | Application::UInt64Binary(..)
                    | Application::Int32Add(..)
                    | Application::Int32Binary(..)
                    | Application::Int32Unary(..)
                    | Application::Int32Scaled(..)
                    | Application::Int64Scaled(..)
            ) || self.is_word32_widening(application)
                || self.is_integer_observation(application)
            {
                self.register_constant_use(root, id);
            }
            let uses = self.uses.get(&root).cloned().unwrap_or_default();
            if !uses.contains(&id) {
                self.uses.insert(root, uses.with_value(id));
                self.class_links.set_weight(root, self.weight(root) + 1);
            }
        }
        self.watch_affine_applications(dependencies);
        let mut pending = PendingUnions::default();
        self.propagate_application(id, record, &mut pending);
        self.relate_machine_application(id, true, &mut pending);
        self.close_pending(pending);
    }

    /// Record an interned constructor application as its class's witness,
    /// joining it with a witness the class already has.
    fn retain_constructor_application(&mut self, id: u64) {
        let root = self.root(id);
        match self.constructor_applications.get(&root).copied() {
            None => {
                self.constructor_applications.insert(root, id);
            }
            Some(existing) if existing != id => {
                let mut pending = PendingUnions::default();
                self.join_constructor_applications(existing, id, &mut pending);
                self.close_pending(pending);
            }
            Some(_) => {}
        }
    }

    /// Two constructor applications in one class denote one value. The same
    /// variant has equal fields; distinct variants cannot be equal, so the
    /// context is empty. A field wrapped in one argument tag also joins the
    /// wrapped values, since a tag only names the field's sort.
    fn join_constructor_applications(
        &mut self,
        left: u64,
        right: u64,
        pending: &mut PendingUnions,
    ) {
        let (Some((left_head, left_fields)), Some((right_head, right_fields))) = (
            self.constructor_fields(left),
            self.constructor_fields(right),
        ) else {
            return;
        };
        if left_head != right_head {
            self.scalar_constant_conflict = true;
            return;
        }
        if left_fields.len() != right_fields.len() {
            return;
        }
        for (left, right) in left_fields.into_iter().zip(right_fields) {
            crate::instrumentation::record_deterministic_work(1);
            pending.push(MergeRule::ConstructorField, (left, right));
            if let (
                Some(Application::Apply(left_tag, left)),
                Some(Application::Apply(right_tag, right)),
            ) = (
                self.written_application(left),
                self.written_application(right),
            ) && left_tag == right_tag
                && self.argument_tags.contains(left_tag)
            {
                pending.push(MergeRule::ConstructorField, (*left, *right));
            }
        }
    }

    /// The head and structural field nodes of a full constructor application.
    fn constructor_fields(&self, mut id: u64) -> Option<(u64, Vec<u64>)> {
        let mut fields = Vec::new();
        while !self.constructor_heads.contains_key(&id) {
            let Some(Application::Apply(head, field)) = self.written_application(id) else {
                return None;
            };
            fields.push(*field);
            id = *head;
        }
        let arity = self.constructor_heads.get(&id)?;
        if fields.len() != *arity {
            return None;
        }
        fields.reverse();
        Some((id, fields))
    }

    fn record_condition_kind_truth(&mut self, node: u64, truth: u8) {
        if let Some(Application::Condition(kind, _, _)) = self.written_application(node).copied() {
            if truth & 1 != 0 {
                self.condition_kinds = self.condition_kinds.with_value((kind, true));
            }
            if truth & 2 != 0 {
                self.condition_kinds = self.condition_kinds.with_value((kind, false));
            }
        }
    }

    fn retain_condition_truth(&mut self, id: u64, truth: u8) {
        let root = self.root(id);
        let previous = self.condition_truth.get(&root).copied().unwrap_or(0);
        let combined = previous | truth;
        self.scalar_constant_conflict |= combined == 3;
        self.record_condition_kind_truth(id, truth);
        if root != id {
            self.record_condition_kind_truth(root, truth);
        }
        if combined != previous {
            self.condition_truth.insert(root, combined);
            if combined == 2 {
                self.cast_disequality_truth(id);
            }
            // Rule C1: a decided `Bool`'s casts are its constant.
            if matches!(combined, 1 | 2)
                && let Some(casts) = self.condition_casts.get(&root).cloned()
            {
                for cast in casts.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    if let Some(link) = self.bool_cast_links.get(&self.root(*cast)).copied() {
                        let constant = if combined == 1 { link.one } else { link.zero };
                        self.pending_cast_unions
                            .push(MergeRule::BoolCast, (*cast, constant));
                    }
                }
                self.flush_cast_unions();
            }
        }
    }

    /// Rule C1: link the cast node `cast` of `b as F` with `b`'s condition
    /// node and the constants 0 and 1 at `F`, and pass on whatever either
    /// side already knows.
    pub(super) fn link_bool_cast(&mut self, cast: u64, condition: u64, zero: u64, one: u64) {
        let cast_root = self.root(cast);
        let condition_root = self.root(condition);
        match self.bool_cast_links.get(&cast_root).copied() {
            // Two casts in one class: `a as F == b as F` holds exactly when
            // `a` and `b` have the same truth.
            Some(link) if self.root(link.condition) != condition_root => {
                self.pending_cast_unions
                    .push(MergeRule::BoolCast, (link.condition, condition));
            }
            Some(_) => {}
            None => {
                self.bool_cast_links.insert(
                    cast_root,
                    BoolCastLink {
                        condition,
                        zero,
                        one,
                    },
                );
            }
        }
        let casts = self
            .condition_casts
            .get(&condition_root)
            .cloned()
            .unwrap_or_default()
            .with_value(cast);
        self.condition_casts.insert(condition_root, casts);
        match self.condition_truth.get(&condition_root).copied() {
            Some(1) => self
                .pending_cast_unions
                .push(MergeRule::BoolCast, (cast, one)),
            Some(2) => self
                .pending_cast_unions
                .push(MergeRule::BoolCast, (cast, zero)),
            _ => {}
        }
        self.cast_value_truth(cast_root);
        if let Some(uses) = self.uses.get(&cast_root).cloned() {
            for application in uses.iter() {
                if self.condition_truth.get(&self.root(*application)) == Some(&2) {
                    self.cast_disequality_truth(*application);
                }
            }
        }
        self.flush_cast_unions();
    }

    /// Rule C1: a cast class that holds a constant decides its `Bool`: 1 is
    /// true, 0 false, and any other value a contradiction.
    fn cast_value_truth(&mut self, class: u64) {
        let Some(link) = self.bool_cast_links.get(&class).copied() else {
            return;
        };
        let value = self
            .int32_constants
            .get(&class)
            .map(|value| i128::from(*value))
            .or_else(|| {
                self.uint64_constants
                    .get(&class)
                    .map(|value| i128::from(*value))
            })
            .or_else(|| {
                self.narrow_constants
                    .get(&class)
                    .map(|value| i128::from(*value))
            });
        match value {
            Some(1) => self.retain_condition_truth(link.condition, 1),
            Some(0) => self.retain_condition_truth(link.condition, 2),
            Some(_) => self.scalar_constant_conflict = true,
            None => {}
        }
    }

    /// Rule C1 read through a disequality: a cast is 0 or 1, so `b as F`
    /// unequal to 0 makes `b` true, and unequal to 1 makes it false. `node`
    /// is a false equality's condition node; one lookup per operand.
    fn cast_disequality_truth(&mut self, node: u64) {
        let Some(Application::Condition(congruence::ConditionKind::MachineEq(_), left, right)) =
            self.written_application(node).copied()
        else {
            return;
        };
        for (cast, other) in [(left, right), (right, left)] {
            let Some(link) = self.bool_cast_links.get(&self.root(cast)).copied() else {
                continue;
            };
            let other = self.root(other);
            if other == self.root(link.zero) {
                self.retain_condition_truth(link.condition, 1);
            } else if other == self.root(link.one) {
                self.retain_condition_truth(link.condition, 2);
            }
        }
        // Two casts that differ: `a as F != b as F` holds exactly when `a`
        // and `b` differ in truth, the `Bool` equality `a == b` is false.
        if let (Some(left), Some(right)) = (
            self.bool_cast_links.get(&self.root(left)).copied(),
            self.bool_cast_links.get(&self.root(right)).copied(),
        ) {
            for (a, b) in [
                (left.condition, right.condition),
                (right.condition, left.condition),
            ] {
                let equality = self.intern_application(Application::Condition(
                    congruence::ConditionKind::BoolEq,
                    a,
                    b,
                ));
                self.retain_condition_truth(equality, 2);
            }
        }
    }

    fn flush_cast_unions(&mut self) {
        if self.closing || self.pending_cast_unions.is_empty() {
            return;
        }
        let unions = std::mem::take(&mut self.pending_cast_unions);
        self.close_pending(unions);
    }

    /// A class stores a narrow constant by its low bits. Interpret those bits
    /// at the cast's source format before selecting the destination class.
    fn unary_constant(&self, op: Int32Unary, operand: u64) -> Option<Node> {
        use crate::kernel::MachineIntegerType as M;
        let word = |bits| Node::literal(M::Int32, bits);
        let Int32Unary::Cast(source, destination) = op else {
            return Some(word(u128::from(
                !(*self.int32_constants.get(&operand)? as u32),
            )));
        };
        let bits = if source.bits() < 32 {
            u128::from(*self.narrow_constants.get(&operand)?) & source.mask()
        } else {
            u128::from(*self.int32_constants.get(&operand)? as u32)
        };
        let value = crate::kernel::MachineIntegerConstant::from_bits(source, bits)
            .expect("the selected bits fit their source width");
        let bits = value.convert_modulo(destination).bits();
        Some(match destination {
            M::Int8 | M::UInt8 => Node::literal(M::UInt8, bits),
            M::Int16 | M::UInt16 => Node::literal(M::UInt16, bits),
            M::Int32 | M::UInt32 => word(bits),
            _ => unreachable!("a word cast produces at most 32 bits"),
        })
    }

    /// Whether `application` widens a 32-bit operand to a 64-bit word, so
    /// that its operand's constant folds it.
    fn is_word32_widening(&self, application: Application) -> bool {
        matches!(application, Application::Apply(function, _)
        if matches!(
            self.machine_heads.get(&function),
            Some(machine_relations::MachineHead::Unary(op))
                if machine_relations::widened_word32_constant(*op, 0).is_some()
        ))
    }

    fn is_integer_observation(&self, application: Application) -> bool {
        matches!(
            application,
            Application::Apply(function, _) if self.integer_observe_heads.contains_key(&function)
        )
    }

    fn observed_machine_constant(
        &self,
        ty: MachineIntegerType,
        operand: u64,
    ) -> Option<num_bigint::BigInt> {
        use MachineIntegerType as M;
        Some(match ty {
            M::Int8 => num_bigint::BigInt::from(*self.narrow_constants.get(&operand)? as u8 as i8),
            M::UInt8 => num_bigint::BigInt::from(*self.narrow_constants.get(&operand)? as u8),
            M::Int16 => {
                num_bigint::BigInt::from(*self.narrow_constants.get(&operand)? as u16 as i16)
            }
            M::UInt16 => num_bigint::BigInt::from(*self.narrow_constants.get(&operand)? as u16),
            M::Int32 => num_bigint::BigInt::from(*self.int32_constants.get(&operand)?),
            M::UInt32 => num_bigint::BigInt::from(*self.int32_constants.get(&operand)? as u32),
            M::Int64 => num_bigint::BigInt::from(*self.uint64_constants.get(&operand)? as i64),
            M::UInt64 => num_bigint::BigInt::from(*self.uint64_constants.get(&operand)?),
            M::Int128 => {
                num_bigint::BigInt::from(*self.machine128_constants.get(&operand)? as i128)
            }
            M::UInt128 => num_bigint::BigInt::from(*self.machine128_constants.get(&operand)?),
        })
    }

    /// A merge can change the key, or just supply a new constant. Only
    /// retire the previous key if this ID was the witness stored under it.
    fn revisit_application(&mut self, id: u64, pending: &mut PendingUnions) {
        let mut record = *self.applications.get(&id).expect("registered application");
        let signature = record.written.signature(self);
        if signature != record.signature {
            if self.signatures.get(&record.signature) == Some(&id) {
                self.signatures.remove(&record.signature);
            }
            record.signature = signature;
            self.applications.insert(id, record);
        }
        self.propagate_application(id, record, pending);
        self.relate_machine_application(id, false, pending);
    }

    fn propagate_application(
        &mut self,
        id: u64,
        RegisteredApplication { written, signature }: RegisteredApplication,
        pending: &mut PendingUnions,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        // Equality inputs merge operands rather than adding a second truth
        // predicate. A disequality becomes contradictory when those operands
        // meet, including after a late congruence merge. Parent-use indexing
        // brings only affected predicates here.
        if matches!(signature, Application::Condition(..))
            && self.condition_truth.get(&self.root(id)) == Some(&2)
        {
            self.cast_disequality_truth(id);
        }
        if let Application::Condition(kind, left, right) = signature
            && left == right
        {
            use congruence::ConditionKind::*;
            let truth = match kind {
                MachineEq(_)
                | AddressEq
                | OffsetEq
                | AlgebraicEq
                | Integer(crate::kernel::IntegerComparisonOperator::Equal)
                | BoolEq
                | FloatIdentity(_)
                | PointerEq => Some(1),
                Integer(crate::kernel::IntegerComparisonOperator::NotEqual) => Some(2),
                _ => None,
            };
            if let Some(truth) = truth {
                self.retain_condition_truth(id, truth);
            }
        }
        if written
            .operands()
            .any(|operand| self.is_non_affine_operand(operand))
        {
            if let Application::Address(block, _) = signature {
                let block = self.address_blocks.get(&block).expect("address block");
                self.mark_non_affine_block(block.clone());
            }
            self.mark_non_affine(id);
        }
        // AddressOffset folds literal int32 indices to byte constants.
        // Join that definitional form without solving any scalar arithmetic.
        if let Application::Int32Scaled(value, width) = signature
            && let Some(value) = self.int32_constants.get(&value)
            && let Some(bytes) = i64::from(*value).checked_mul(width)
        {
            let constant = self.intern_node(Node::Constant(bytes));
            pending.push(MergeRule::ScaleConstant, (id, constant));
        }
        // Full-word equality selects the index value. Scaling is exact
        // offset arithmetic: preserve signedness and reject products outside
        // i64 rather than folding their wrapped low bits.
        if let Application::Int64Scaled(value, width, unsigned) = signature
            && let Some(bits) = self.uint64_constants.get(&value).copied()
            && let Some(index) = if unsigned {
                i64::try_from(bits).ok()
            } else {
                Some(bits as i64)
            }
            && let Some(bytes) = index.checked_mul(width)
        {
            let constant = self.intern_node(Node::Constant(bytes));
            pending.push(MergeRule::ScaleConstant, (id, constant));
        }
        // AddressOffset removes zero addends at construction. Retain
        // that identity when a selected scaled index learns zero later;
        // parent-use indexing then reconnects the existing address and reads.
        if let Application::Add(left, right) = signature
            && let Some(zero) = self.nodes.get(&Node::Constant(0)).copied()
        {
            let zero = self.root(zero);
            if left == zero {
                pending.push(MergeRule::OffsetDefinition, (id, right));
            } else if right == zero {
                pending.push(MergeRule::OffsetDefinition, (id, left));
            }
        }
        // The checking constructor removes a zero addend. Keep that same
        // equality on shared word nodes, including when an operand learns zero.
        if let Application::Int32Add(left, right) = signature {
            if self.int32_constants.get(&left) == Some(&0) {
                pending.push(MergeRule::WordIdentity, (id, right));
            } else if self.int32_constants.get(&right) == Some(&0) {
                pending.push(MergeRule::WordIdentity, (id, left));
            }
        }
        // Folding this sum wraps at 32 bits. C signed definedness remains
        // a separate obligation.
        if let Application::Int32Add(left, right) = signature
            && let (Some(left), Some(right)) = (
                self.int32_constants.get(&left),
                self.int32_constants.get(&right),
            )
        {
            let value = left.wrapping_add(*right) as u32;
            let constant = self.intern_node(Node::literal(MachineIntegerType::Int32, value.into()));
            pending.push(MergeRule::WordIdentity, (id, constant));
        }
        // Root-local identities formerly supplied by the boxed checking
        // constructors. Each firing reads the two selected operand summaries;
        // class merges revisit only indexed parent applications.
        if let Application::Int32Binary(op, left, right) = signature {
            use MachineBinaryOp as M;
            let (format, operation) = op.parts();
            let a = self.int32_constants.get(&left).copied().map(|v| v as u32);
            let b = self.int32_constants.get(&right).copied().map(|v| v as u32);
            let identity = match operation {
                M::Subtract if b == Some(0) => Some(left),
                M::Multiply if a == Some(1) => Some(right),
                M::Multiply | M::Divide if b == Some(1) => Some(left),
                M::BitwiseAnd if a == Some(u32::MAX) => Some(right),
                M::BitwiseAnd if b == Some(u32::MAX) => Some(left),
                M::BitwiseOr | M::BitwiseXor if a == Some(0) => Some(right),
                M::BitwiseOr | M::BitwiseXor | M::ShiftRight if b == Some(0) => Some(left),
                M::BitwiseAnd | M::BitwiseOr if left == right => Some(left),
                _ => None,
            };
            let constant = match operation {
                M::Subtract | M::BitwiseXor if left == right => Some(0),
                M::Multiply | M::BitwiseAnd if a == Some(0) || b == Some(0) => Some(0),
                M::BitwiseOr if a == Some(u32::MAX) || b == Some(u32::MAX) => Some(u32::MAX),
                _ => None,
            };
            if let Some(other) = identity {
                pending.push(MergeRule::WordIdentity, (id, other));
            } else if let Some(value) = constant {
                let other =
                    self.intern_node(Node::literal(MachineIntegerType::Int32, value.into()));
                pending.push(MergeRule::WordIdentity, (id, other));
            }
            if let (Some(a), Some(b)) = (a, b)
                && let Some(value) = operation.evaluate_word32(format, a, b)
            {
                let literal =
                    self.intern_node(Node::literal(MachineIntegerType::Int32, value.into()));
                pending.push(MergeRule::WordIdentity, (id, literal));
            }
        }
        if let Application::Int32Unary(op, value) = signature
            && let Some(node) = self.unary_constant(op, value)
        {
            let literal = self.intern_node(node);
            pending.push(MergeRule::WordIdentity, (id, literal));
        }
        if let Application::UInt64Binary(op, left, right) = signature
            && let (Some(a), Some(b)) = (
                self.uint64_constants.get(&left).copied(),
                self.uint64_constants.get(&right).copied(),
            )
        {
            let value = match op {
                UInt64Binary::Add => Some(a.wrapping_add(b)),
                UInt64Binary::Subtract => Some(a.wrapping_sub(b)),
                UInt64Binary::Multiply => Some(a.wrapping_mul(b)),
                UInt64Binary::Divide => a.checked_div(b),
                UInt64Binary::Remainder => a.checked_rem(b),
                UInt64Binary::And => Some(a & b),
                UInt64Binary::Or => Some(a | b),
                UInt64Binary::Xor => Some(a ^ b),
            };
            if let Some(value) = value {
                let literal =
                    self.intern_node(Node::literal(MachineIntegerType::UInt64, value.into()));
                pending.push(MergeRule::WordIdentity, (id, literal));
            }
        }
        // A widening of a 32-bit class that holds a constant is that
        // constant's 64-bit word, as the narrow conversions above fold. One
        // lookup per firing; the operand class learning its constant later
        // reindexes this application through `constant_uses`.
        if let Application::Apply(function, operand) = signature
            && let Some(machine_relations::MachineHead::Unary(op)) =
                self.machine_heads.get(&function).copied()
            && let Some(value) = self.int32_constants.get(&operand).copied()
            && let Some(bits) = machine_relations::widened_word32_constant(op, value)
        {
            let literal = self.intern_node(Node::literal(MachineIntegerType::UInt64, bits.into()));
            pending.push(MergeRule::WordIdentity, (id, literal));
        }
        // An Integer observation of a machine class holding a constant joins
        // that canonical Integer literal on demand, without eagerly interning
        // typed spellings for every machine width.
        if let Application::Apply(function, operand) = signature
            && let Some(ty) = self.integer_observe_heads.get(&function).copied()
            && let Some(value) = self.observed_machine_constant(ty, operand)
        {
            let unit = if value == 0.into() {
                Some(IntegerUnit::Zero)
            } else if value == 1.into() {
                Some(IntegerUnit::One)
            } else {
                None
            };
            let literal = self.intern_node(Node::IntegerAtom(
                crate::kernel::IntegerTerm::Constant(value).into(),
            ));
            if let Some(unit) = unit {
                self.record_integer_unit_literal(literal, unit);
            }
            if self.root(id) != self.root(literal) {
                pending.push(MergeRule::IntegerIdentity, (id, literal));
            }
        }
        if let Some(other) = self.signatures.get(&signature) {
            if *other != id {
                pending.push(MergeRule::Congruence, (id, *other));
            }
        } else {
            self.signatures.insert(signature, id);
        }
    }

    fn join(&mut self, rule: MergeRule, pair: (u64, u64)) -> bool {
        let mut pending = PendingUnions::default();
        pending.push(rule, pair);
        self.close_pending(pending)
    }

    fn close_pending(&mut self, mut pending: PendingUnions) -> bool {
        let mut changed = false;
        let was_closing = std::mem::replace(&mut self.closing, true);
        loop {
            pending.append(&mut self.pending_cast_unions);
            let Some((left, right, rule)) = pending.pop() else {
                if !self.pending_machine_relations.is_empty() && !self.relating_machine_terms {
                    self.fire_machine_relation(&mut pending);
                    continue;
                }
                if !self.relating_machine_terms {
                    self.pending_machine_relations.end_closure();
                }
                break;
            };
            crate::instrumentation::record_deterministic_work(1);
            #[cfg(test)]
            self.sorts.check(rule, left, right);
            let mut kept = self.root(left);
            let mut moved = self.root(right);
            if kept == moved {
                continue;
            }
            if self.weight(kept) < self.weight(moved) {
                std::mem::swap(&mut kept, &mut moved);
            }
            let learns_offset_zero = self
                .nodes
                .get(&Node::Constant(0))
                .is_some_and(|zero| self.root(*zero) == moved);
            let definition = rule.is_definition() || self.address_nodes.contains(&kept);
            if definition {
                self.watch_affine_definition(kept, moved);
            }
            let non_affine = !definition
                || self.non_affine_classes.contains(&kept)
                || self.non_affine_classes.contains(&moved);
            if non_affine {
                self.mark_non_affine(kept);
                self.mark_non_affine(moved);
            }
            if let Some(witness) = self.pointer_value_witnesses.get(&moved).cloned() {
                self.pointer_value_witnesses.remove(&moved);
                self.retain_pointer_value_witness(kept, witness);
            }
            if let Some(value) = self.pointer_values.get(&moved).cloned() {
                self.pointer_values.remove(&moved);
                // Structured block-relative addresses also feed the affine
                // index. Constructor projection handles all value fields.
                if let Some(previous) = self.pointer_values.get(&kept) {
                    self.pointer_address_merges
                        .push_back((previous.address().clone(), value.address().clone()));
                }
                self.retain_pointer_value(kept, value);
            }
            if let Some(value) = self.bounds_values.get(&moved).cloned() {
                self.bounds_values.remove(&moved);
                Self::retain_pointer(&mut self.bounds_values, kept, Cow::Owned(value));
            }
            self.merge_affine_applications(moved, kept);
            let weight = self.weight(kept) + self.weight(moved);
            self.merge_address_offsets(moved, kept, &mut pending);
            self.merge_stated_endpoints(moved, kept);
            if let Some(moved_addresses) = self.addresses_by_offset.get(&moved).cloned() {
                let mut kept_addresses = self
                    .addresses_by_offset
                    .get(&kept)
                    .cloned()
                    .unwrap_or_default();
                for (block, address) in moved_addresses.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    if !kept_addresses.contains_key(block) {
                        kept_addresses.insert(*block, *address);
                    }
                }
                self.addresses_by_offset.remove(&moved);
                self.addresses_by_offset.insert(kept, kept_addresses);
            }
            self.merge_storage_addresses(moved, kept);
            if let Some(freed) = self.freed_addresses.get(&moved).cloned() {
                self.freed_addresses.remove(&moved);
                self.freed_addresses.insert(kept, freed);
            }
            if let Some(joined) = self.freed_places.merge(moved, kept) {
                for ranges in &mut self.coverage_ranges {
                    ranges.merge_places(joined);
                }
            }
            if let Some(pointer) = self.numeric_addresses.get(&moved).cloned() {
                self.numeric_addresses.remove(&moved);
                self.retain_numeric_address(kept, pointer);
            }
            self.merge_pointer_facts(moved, kept);
            for ranges in &mut self.coverage_ranges {
                ranges.merge_classes(moved, kept);
            }
            self.merge_constructor_matches(moved, kept);
            if let Some(constructor) = self.algebraic_constructors.get(&moved).cloned() {
                crate::instrumentation::record_deterministic_work(1);
                self.algebraic_constructors.remove(&moved);
                if !self.algebraic_constructors.contains_key(&kept) {
                    self.algebraic_constructors.insert(kept, constructor);
                }
            }
            if let Some(application) = self.constructor_applications.get(&moved).copied() {
                self.constructor_applications.remove(&moved);
                match self.constructor_applications.get(&kept).copied() {
                    Some(existing) => {
                        self.join_constructor_applications(existing, application, &mut pending);
                    }
                    None => {
                        self.constructor_applications.insert(kept, application);
                    }
                }
            }
            Self::merge_additive_spellings(
                &mut self.additive_addresses,
                moved,
                kept,
                Self::prefer_wide_address,
            );
            Self::merge_additive_spellings(
                &mut self.additive_offsets,
                moved,
                kept,
                Self::prefer_wide_offset,
            );
            self.merge_alignment_witnesses(moved, kept);
            if let Some((lower, upper)) = self.signed_int32_intervals.get(&moved).copied() {
                crate::instrumentation::record_deterministic_work(1);
                let (kept_lower, kept_upper) = self
                    .signed_int32_intervals
                    .get(&kept)
                    .copied()
                    .unwrap_or((i64::from(i32::MIN), i64::from(i32::MAX)));
                self.signed_int32_intervals.remove(&moved);
                self.signed_int32_intervals
                    .insert(kept, (lower.max(kept_lower), upper.min(kept_upper)));
            }
            // Rule C1's links follow their classes.
            if let Some(moved_casts) = self.condition_casts.get(&moved).cloned() {
                self.condition_casts.remove(&moved);
                let mut kept_casts = self.condition_casts.get(&kept).cloned().unwrap_or_default();
                for cast in moved_casts.iter() {
                    kept_casts = kept_casts.with_value(*cast);
                }
                self.condition_casts.insert(kept, kept_casts);
            }
            if let Some(link) = self.bool_cast_links.get(&moved).copied() {
                self.bool_cast_links.remove(&moved);
                match self.bool_cast_links.get(&kept).copied() {
                    Some(kept_link) => self
                        .pending_cast_unions
                        .push(MergeRule::BoolCast, (kept_link.condition, link.condition)),
                    None => {
                        self.bool_cast_links.insert(kept, link);
                    }
                }
            }
            if let Some(truth) = self.condition_truth.get(&moved).copied() {
                self.condition_truth.remove(&moved);
                self.retain_condition_truth(kept, truth);
            } else if let Some(truth) = self.condition_truth.get(&kept).copied() {
                self.record_condition_kind_truth(moved, truth);
            }
            self.class_links.merge(moved, kept, weight);
            self.history = Some(Arc::new(MergeHistory {
                depth: self.history.as_ref().map_or(1, |node| node.depth + 1),
                merge: TermClassMerge { moved, kept },
                parent: self.history.clone(),
            }));
            let kept_was_settled = self.int32_constants.contains_key(&kept);
            let moved_uses = self.uses.get(&moved).cloned().unwrap_or_default();
            let mut kept_uses = self.uses.get(&kept).cloned().unwrap_or_default();
            // Equality and congruence have already justified this union.
            // Distinct literal values in either width make the context empty;
            // retaining one folding representative must not erase that fact.
            if let (Some(left), Some(right)) = (
                self.int32_constants.get(&kept),
                self.int32_constants.get(&moved),
            ) {
                self.scalar_constant_conflict |= left != right;
                if left != right {
                    self.mark_scalar_conflict(kept);
                    let uses = self.constant_uses.get(&moved).cloned().unwrap_or_default();
                    for id in uses.iter() {
                        self.mark_scalar_conflict(*id);
                    }
                }
            }
            if let Some(moved_handle) = self.thread_handles.get(&moved).copied() {
                let joined = match self.thread_handles.get(&kept).copied() {
                    None => moved_handle,
                    Some(kept_handle) if kept_handle == moved_handle => kept_handle,
                    Some(_) => None,
                };
                self.thread_handles.insert(kept, joined);
                self.thread_handles.remove(&moved);
            }
            if let Some(value) = self.uint64_constants.get(&moved).copied() {
                if let Some(previous) = self.uint64_constants.get(&kept) {
                    self.scalar_constant_conflict |= *previous != value;
                    if *previous != value {
                        self.mark_scalar_conflict(kept);
                    }
                } else {
                    self.uint64_constants.insert(kept, value);
                    let uses = self.constant_uses.get(&kept).cloned().unwrap_or_default();
                    for id in uses.iter() {
                        self.revisit_application(*id, &mut pending);
                    }
                }
                self.uint64_constants.remove(&moved);
            }
            if let Some(value) = self.machine128_constants.get(&moved).copied() {
                if let Some(previous) = self.machine128_constants.get(&kept) {
                    if *previous != value {
                        self.mark_scalar_conflict(kept);
                    }
                } else {
                    self.machine128_constants.insert(kept, value);
                    let uses = self.constant_uses.get(&kept).cloned().unwrap_or_default();
                    for id in uses.iter() {
                        self.revisit_application(*id, &mut pending);
                    }
                }
                self.machine128_constants.remove(&moved);
            }
            let narrow = [kept, moved].map(|id| self.narrow_constants.get(&id).copied());
            match narrow {
                [Some(left), Some(right)] if left != right => {
                    self.scalar_constant_conflict = true;
                    self.mark_scalar_conflict(kept);
                }
                [None, Some(value)] => {
                    self.narrow_constants.insert(kept, value);
                    let uses = self.constant_uses.get(&kept).cloned().unwrap_or_default();
                    for id in uses.iter() {
                        self.revisit_application(*id, &mut pending);
                    }
                }
                _ => {}
            }
            self.narrow_constants.remove(&moved);
            // A class learns a literal only once. Its existing applications
            // then need constant evaluation as well as the moved applications.
            if !self.int32_constants.contains_key(&kept)
                && let Some(value) = self.int32_constants.get(&moved).copied()
            {
                self.int32_constants.insert(kept, value);
                let literal_uses = self.constant_uses.get(&kept).cloned().unwrap_or_default();
                for id in literal_uses.iter() {
                    self.revisit_application(*id, &mut pending);
                }
            }
            self.int32_constants.remove(&moved);
            self.merge_integer_identities(moved, kept, &mut pending);
            // Rule C1: a cast class that learned a constant decides its `Bool`.
            self.cast_value_truth(kept);
            self.merge_scalar_witnesses(moved, kept, kept_was_settled, &mut pending);
            if let Some(moved_literal_uses) = self.constant_uses.get(&moved).cloned() {
                self.constant_uses.remove(&moved);
                let mut kept_literal_uses =
                    self.constant_uses.get(&kept).cloned().unwrap_or_default();
                for id in moved_literal_uses.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    // Direct uses are reindexed below. The left operand of
                    // a curried narrow operation only needs this notification
                    // when it first acquires a literal.
                    if matches!(narrow, [Some(_), None]) && !moved_uses.contains(id) {
                        self.revisit_application(*id, &mut pending);
                    }
                    kept_literal_uses = kept_literal_uses.with_value(*id);
                }
                self.constant_uses.insert(kept, kept_literal_uses);
            }
            // A zero literal joining the heavier offset class changes its
            // value without changing that class's root. Revisit only its
            // existing addition parents, just as scalar literal propagation
            // revisits its selected constant uses.
            if learns_offset_zero {
                let additions = self.constant_uses.get(&kept).cloned().unwrap_or_default();
                for id in additions.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    if matches!(self.written_application(*id), Some(Application::Add(..))) {
                        self.revisit_application(*id, &mut pending);
                    }
                }
            }
            self.merge_machine_relations(moved, kept);
            for id in moved_uses.iter() {
                crate::instrumentation::record_deterministic_work(1);
                kept_uses = kept_uses.with_value(*id);
                self.revisit_application(*id, &mut pending);
            }
            self.uses.remove(&moved);
            if !kept_uses.is_empty() {
                self.uses.insert(kept, kept_uses);
            }
            changed = true;
        }
        self.closing = was_closing;
        if !was_closing {
            self.relate_compared_addresses();
            self.fire_queued_constructor_matches();
        }
        changed
    }
}

/// Separates a contract's name from its values in a function-contract group.
pub(super) const CONTRACT_VALUES_SEPARATOR: char = '\u{1f}';

/// The group a contract fact belongs to: the contract's name, then the
/// values it fixes for the contract's value parameters, so one group holds
/// the facts that call the same contract with the same values. A contract
/// with no value parameters is grouped by its name alone.
fn function_contract_group(name: &str, values: &[crate::kernel::Term]) -> String {
    if values.is_empty() {
        return name.to_string();
    }
    format!("{name}{CONTRACT_VALUES_SEPARATOR}{values:?}")
}

#[cfg(test)]
mod tests {
    use super::super::EqualityGraph;
    use super::*;
    use crate::kernel::{
        Address, CarrierWidth, MachineOperandView::Shared, PureFactContext, StoredConditionTerm,
    };

    fn var(id: u64) -> AddressOffset {
        AddressOffset::variable(Variable(id))
    }
    fn equality(left: &AddressOffset, right: &AddressOffset) -> crate::kernel::StoredConditionTerm {
        StoredConditionTerm::address_offset_equal(&left.clone(), &right.clone())
    }

    fn add(left: AddressOffset, right: AddressOffset) -> AddressOffset {
        // Preserve nested applications rather than folding constants here.
        AddressOffset::raw_add(left, right)
    }

    #[test]
    fn a_late_constant_folds_the_cast_at_its_written_width_and_sign() {
        use crate::kernel::MachineIntegerType::*;
        use crate::kernel::test_terms::{machine_literal, machine_variable};
        let _session = crate::kernel::VerificationSession::enter();
        for (source, destination, input, output) in [
            (Int8, Int32, 0xff, 0xffff_ffff),
            (UInt8, UInt32, 0xff, 0xff),
            (Int16, UInt32, 0x8000, 0xffff_8000),
            (UInt16, Int32, 0x8000, 0x8000),
            (Int32, UInt8, 0xffff_ff80, 0x80),
            (UInt32, Int16, 0x9876_abcd, 0xabcd),
        ] {
            let mut terms = TermClasses::default();
            let x = machine_variable(source, Variable(991_304));
            let cast = x.checking_machine_cast(source, destination);
            let value = machine_literal(source, input);
            let expected = machine_literal(destination, output);
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let [cast, expected] = terms.machine_classes(
                CarrierWidth::native(destination),
                [Shared(&cast), Shared(&expected)],
            );
            assert_ne!(terms.root(cast), terms.root(expected));
            terms.add_machine_equality(CarrierWidth::native(source), [Shared(&x), Shared(&value)]);
            assert_eq!(
                terms.root(cast),
                terms.root(expected),
                "{source:?} to {destination:?}"
            );
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }

    #[test]
    fn reconstructed_pointer_coordinates_keep_the_original_word_cold() {
        for word_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let bits = crate::kernel::test_terms::uint64_binary(
                MachineBinaryOp::Add,
                crate::kernel::test_terms::machine_variable(
                    MachineIntegerType::UInt64,
                    Variable(991_303),
                ),
                crate::kernel::test_terms::uint64_literal(8),
            );
            let address = Address::from_integer_address(Shared(&bits)).unwrap();
            let AddressBase::PureFunctionApplication(application) = &address.base else {
                panic!("reconstructed address");
            };
            let slot = application.integer_address_root().unwrap();
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let mut graph = TermClasses::default();
            let expected =
                word_first.then(|| graph.intern_shared_machine(&bits, CarrierWidth::Bits64));
            let pointer = graph
                .address(address.base.clone(), address.offset.clone())
                .0;
            let numeric = graph.read_address(pointer);
            let expected = expected
                .unwrap_or_else(|| graph.intern_shared_machine(&bits, CarrierWidth::Bits64));
            assert_eq!(graph.root(numeric), graph.root(expected));
            assert_ne!(graph.root(pointer), graph.root(expected));
            assert!(!slot.has_machine_leaf_output());
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }

    #[test]
    fn affine_registration_retains_shared_machine_atoms() {
        use crate::kernel::{KernelTermExport, MachineOperandView as V};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let root = crate::kernel::test_terms::int32_add(
            crate::kernel::test_terms::int32_variable(991301),
            crate::kernel::test_terms::int32_variable(991302),
        );
        let mut affine = AffineOffset::constant(12);
        affine
            .add_atom(
                OffsetAtom::Int32(MachineAtom::from_operand(format, V::Shared(&root))),
                4,
            )
            .unwrap();
        let written = AddressOffset::add(
            AddressOffset::constant(12),
            crate::kernel::test_terms::scale_int32_root(root, 4),
        );
        let mut terms = TermClasses::default();
        let exports = KernelTermExport::machine_export_count();
        let shared = terms.intern_affine_offset(&affine).unwrap();
        let native = terms.intern(&written);
        assert_eq!(terms.root(shared), terms.root(native));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn addition_congruence_handles_both_operands_and_insertion_orders() {
        for equality_first in [false, true] {
            let mut graph = EqualityGraph::default();
            let (a, b, c, d) = (var(100), var(101), var(102), var(103));
            let (left, right) = (var(104), var(105));
            if equality_first {
                graph.add_offset_equality(&a, &b);
                graph.add_offset_equality(&c, &d);
            }
            graph.add_offset_equality(&add(a.clone(), c.clone()), &left);
            graph.add_offset_equality(&add(b.clone(), d.clone()), &right);
            if !equality_first {
                assert!(!graph.are_offsets_equal(&left, &right));
                graph.add_offset_equality(&a, &b);
                assert!(!graph.are_offsets_equal(&left, &right));
                graph.add_offset_equality(&c, &d);
            }
            // Query the aliases, not the addition trees: closure must already
            // have propagated the operand equalities into their parents.
            assert!(graph.are_offsets_equal(&left, &right));
        }
    }

    #[test]
    fn addition_congruence_propagates_nested_late_merges_and_is_branch_local() {
        let nested = |mut term| {
            for i in 0..64 {
                term = add(term, var(200 + i));
            }
            term
        };
        let (a, b, left, right) = (var(110), var(111), var(112), var(113));
        let mut parent = EqualityGraph::default();
        parent.add_offset_equality(&nested(a.clone()), &left);
        parent.add_offset_equality(&nested(b.clone()), &right);
        let sibling = parent.clone();
        let mut branch = parent.clone();
        branch.add_offset_equality(&a, &b);
        assert!(branch.are_offsets_equal(&left, &right));
        assert!(!parent.are_offsets_equal(&left, &right));
        assert!(!sibling.are_offsets_equal(&left, &right));
    }

    #[test]
    fn addition_congruence_does_not_cancel_or_equate_distinct_displacements() {
        let (a, b, c) = (var(120), var(121), var(122));
        let mut graph = EqualityGraph::default();
        graph.add_offset_equality(&add(a.clone(), c.clone()), &add(b.clone(), c.clone()));
        assert!(!graph.are_offsets_equal(&a, &b));
        graph.add_offset_equality(&a, &b);
        assert!(!graph.are_offsets_equal(
            &add(a, AddressOffset::constant(1)),
            &add(b, AddressOffset::constant(2)),
        ));
    }

    #[test]
    fn addition_congruence_closes_cycles_without_generating_terms() {
        let a = var(130);
        let b = add(a.clone(), var(131));
        let c = add(b.clone(), var(131));
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_offsets_equal(&a, &c));
        graph.add_offset_equality(&a, &b);
        assert!(graph.are_offsets_equal(&a, &c));
    }

    #[test]
    fn addition_congruence_matches_a_small_exhaustive_closure() {
        // Independent oracle for the term-class fragment: repeatedly scan
        // every pair of applications, relabeling a flat partition. The public
        // graph query additionally accepts affine equalities, so compare the
        // indexed term classes directly with this congruence-only oracle.
        let mut terms = vec![var(300), var(301), var(302)];
        let mut applications = Vec::new();
        for left in 0..3 {
            for right in 0..3 {
                applications.push((terms.len(), left, right));
                terms.push(add(terms[left].clone(), terms[right].clone()));
            }
        }
        for left in 3..12 {
            applications.push((terms.len(), left, 0));
            terms.push(add(terms[left].clone(), terms[0].clone()));
        }
        fn join(classes: &mut [usize], left: usize, right: usize) -> bool {
            let (left, right) = (classes[left], classes[right]);
            if left == right {
                return false;
            }
            for class in classes {
                if *class == right {
                    *class = left;
                }
            }
            true
        }
        for seed in 1..=4u64 {
            let mut graph = TermClasses::default();
            for term in &terms {
                assert!(graph.are_equal(term, term));
            }
            let mut classes = (0..terms.len()).collect::<Vec<_>>();
            let mut random = seed;
            for _ in 0..8 {
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                let left = (random >> 32) as usize % terms.len();
                random = random.wrapping_mul(6364136223846793005).wrapping_add(1);
                let right = (random >> 32) as usize % terms.len();
                graph.add_equality(&terms[left], &terms[right]);
                join(&mut classes, left, right);
                loop {
                    let mut changed = false;
                    for &(a, al, ar) in &applications {
                        for &(b, bl, br) in &applications {
                            if classes[al] == classes[bl] && classes[ar] == classes[br] {
                                changed |= join(&mut classes, a, b);
                            }
                        }
                    }
                    if !changed {
                        break;
                    }
                }
                for (a, left) in terms.iter().enumerate() {
                    for (b, right) in terms.iter().enumerate() {
                        assert_eq!(
                            graph.are_equal(left, right),
                            classes[a] == classes[b],
                            "seed={seed}, a={a}, b={b}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn affine_completeness_follows_only_affected_address_dependencies() {
        let base = Address::symbolic(Variable(895_050));
        let other = Address::symbolic(Variable(895_051));
        let alias = Address::symbolic(Variable(895_052));
        let mut graph = EqualityGraph::default();
        graph.register_address(&base.with_offset(add(var(895_053), var(895_054))));
        graph.register_address(&other.offset_by_bytes(8));
        let sibling = graph.clone();
        graph.add_offset_equality(&var(895_053), &var(895_055));
        assert!(!graph.affine_addresses_complete(&base.base));
        assert!(graph.affine_addresses_complete(&other.base));
        assert!(sibling.affine_addresses_complete(&base.base));
        // A newly registered parent inherits the already-affected operand.
        let late = Address::symbolic(Variable(895_056));
        graph.register_address(&late.with_offset(add(var(895_055), var(895_057))));
        assert!(!graph.affine_addresses_complete(&late.base));
        graph.add_equality(&base, &alias);
        assert!(!graph.affine_addresses_complete(&alias.base));
        assert!(graph.affine_addresses_complete(&other.base));
    }

    /// `k == 0` puts `4 * k` in the class of offset 0. Every block has an
    /// address there, and only one with an address at `4 * k` is affected.
    #[test]
    fn a_literal_offset_equal_to_a_symbolic_one_affects_only_blocks_that_use_it() {
        for value in [0, 1] {
            let index = crate::kernel::test_terms::int32_variable(895_100);
            let scaled = crate::kernel::test_terms::scaled_int32_node(index.clone(), 4);
            let array = Address::symbolic(Variable(895_101));
            let block = Address::symbolic(Variable(895_102));
            let late = Address::symbolic(Variable(895_103));
            let mut graph = EqualityGraph::default();
            for base in [&array, &block] {
                graph.register_address(base);
                graph.register_address(&base.offset_by_bytes(4));
            }
            graph.register_address(&array.with_offset(scaled.clone()));
            graph.add_int32_equality(&index, &crate::kernel::test_terms::int32_literal(value));
            assert!(!graph.affine_addresses_complete(&array.base));
            assert!(graph.affine_addresses_complete(&block.base));
            // Addresses registered later follow the same rule.
            graph.register_address(&late.offset_by_bytes(4));
            graph.register_address(&late);
            assert!(graph.affine_addresses_complete(&late.base));
            graph.register_address(&late.with_offset(scaled.clone()));
            assert!(!graph.affine_addresses_complete(&late.base));
        }
    }

    /// `p == a + 4 * k` and `k == 0`, learned in any order with `a` and `p`
    /// registered before or after: `a` and `p` overlap at coordinates that
    /// differ, so neither block may be reported complete.
    #[test]
    fn a_pointer_at_a_symbolic_offset_that_is_a_literal_stays_incomplete() {
        let index = crate::kernel::test_terms::int32_variable(895_110);
        let scaled = crate::kernel::test_terms::scaled_int32_node(index.clone(), 4);
        for (a, p) in [(895_111, 895_112), (895_112, 895_111)] {
            let array = Address::symbolic(Variable(a));
            let pointer = Address::symbolic(Variable(p));
            for order in 0..24 {
                let mut steps = vec![0, 1, 2, 3];
                let mut rest = order;
                let mut graph = EqualityGraph::default();
                while !steps.is_empty() {
                    let step = steps.remove(rest % steps.len());
                    rest /= steps.len() + 1;
                    match step {
                        0 => drop(graph.register_address(&array)),
                        1 => drop(graph.register_address(&pointer)),
                        2 => drop(graph.add_equality(&pointer, &array.with_offset(scaled.clone()))),
                        _ => drop(graph.add_int32_equality(
                            &index,
                            &crate::kernel::test_terms::int32_literal(0),
                        )),
                    };
                }
                assert!(
                    !graph.affine_addresses_complete(&array.base),
                    "order {order}"
                );
                assert!(
                    !graph.affine_addresses_complete(&pointer.base),
                    "order {order}"
                );
            }
        }
    }

    #[test]
    fn a_late_address_links_existing_dependencies_and_finds_a_prior_alias() {
        let base = Address::symbolic(Variable(895_060)).base.clone();
        let child = var(895_061);
        let parent = add(child.clone(), var(895_062));
        let outer = add(parent.clone(), var(895_063));
        let mut graph = TermClasses::default();
        graph.intern(&outer);
        let child_id = graph.intern(&child);
        assert!(!graph.affine_uses.contains_key(&child_id));
        let mut early = graph.clone();
        early.add_equality(&child, &var(895_064));
        early.address(base.clone(), outer.clone());
        assert!(!early.affine_addresses_complete(&base));
        graph.address(base.clone(), outer);
        assert!(graph.affine_addresses_complete(&base));
        graph.add_equality(&child, &var(895_064));
        assert!(!graph.affine_addresses_complete(&base));
    }

    #[test]
    fn offset_equality_is_transitive_symmetric_and_branch_local() {
        let (a, b, c) = (var(1), var(2), var(3));
        let mut parent = EqualityGraph::default();
        parent.add_offset_equality(&a, &b);
        let mut branch = parent.clone();
        branch.add_offset_equality(&b, &c);
        assert!(branch.are_offsets_equal(&c, &a));
        assert!(branch.are_offsets_equal(&a, &a));
        assert!(!parent.are_offsets_equal(&a, &c));
        let plus_one = |x| AddressOffset::raw_add(x, AddressOffset::constant(1));
        assert!(branch.are_offsets_equal(&plus_one(a).clone(), &plus_one(c).clone()));
    }

    #[test]
    fn late_wide_constants_reconnect_offsets_without_using_low_words_or_wrapping() {
        let value = crate::kernel::test_terms::uint64_var(Variable(895_080));
        let base = Address::symbolic(Variable(895_081));
        let scaled = |width, unsigned| {
            base.with_offset(crate::kernel::test_terms::scaled_int64_root(
                value.clone(),
                width,
                unsigned,
            ))
        };
        for unsigned in [false, true] {
            for width in [1, 4, 8] {
                let pointer = scaled(width, unsigned);
                let mut graph = EqualityGraph::default();
                assert!(!graph.are_equal(&pointer, &base));
                let sibling = graph.clone();
                graph.add_uint64_equality(&value, &crate::kernel::test_terms::uint64_literal(0));
                assert!(
                    graph.are_equal(&pointer, &base),
                    "late zero: {width}, {unsigned}"
                );
                assert!(!sibling.are_equal(&pointer, &base));
            }
        }
        let mut low_word_only = EqualityGraph::default();
        low_word_only.add_int32_equality(
            &value.checking_low_word(),
            &crate::kernel::test_terms::int32_literal(0),
        );
        assert!(!low_word_only.are_equal(&scaled(1, true), &base));
        let mut high_word = EqualityGraph::default();
        high_word.add_uint64_equality(
            &value,
            &crate::kernel::test_terms::uint64_literal(1u64 << 32),
        );
        assert!(high_word.are_equal(
            &scaled(4, true),
            &base.with_offset(AddressOffset::constant(4i64 << 32))
        ));
        assert!(!high_word.are_equal(&scaled(4, true), &base));
        let mut overflow = EqualityGraph::default();
        overflow.add_uint64_equality(
            &value,
            &crate::kernel::test_terms::uint64_literal(1u64 << 63),
        );
        for unsigned in [false, true] {
            assert!(!overflow.are_equal(&scaled(2, unsigned), &base));
        }
    }

    #[test]
    fn offset_equality_preserves_width_signedness_and_state_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let scaled = |value, width, unsigned| {
            crate::kernel::test_terms::scaled_int64_root(value, width, unsigned)
        };
        let value = crate::kernel::test_terms::uint64_var(Variable(10));
        let signed = scaled(value.clone(), 4, false);
        let target = var(11);
        let mut graph = EqualityGraph::default();
        graph.add_offset_equality(&signed, &target);
        assert!(!graph.are_offsets_equal(&scaled(value.clone(), 8, false), &target));
        assert!(!graph.are_offsets_equal(&scaled(value, 4, true), &target));
        let before = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("offset", 8),
        );
        let address = Address::symbolic(Variable(12));
        let after = crate::kernel::intern_memory(before.memory().clone().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(9),
        ));
        let load = |memory: &crate::kernel::SharedMemory| {
            crate::kernel::test_terms::uint64_var(
                crate::kernel::load_variable_for_cell_with_origin(
                    &crate::kernel::ProgramPoint::starting_at((memory).memory()),
                    &address,
                    crate::kernel::LoadKind::Int32,
                    8,
                    &crate::kernel::ProgramPoint::starting_at((memory).memory()),
                ),
            )
        };
        let old = scaled(load(&before), 4, false);
        let new = scaled(load(&after), 4, false);
        graph.add_offset_equality(&old, &target);
        assert!(!graph.are_offsets_equal(&new, &target));
        assert!(!graph.are_offsets_equal(&add(new, var(13)), &add(target, var(13))));
    }

    #[test]
    fn offset_context_restriction_preserves_only_retained_equalities() {
        let (a, b, c) = (var(20), var(21), var(22));
        let ab = equality(&a, &b);
        let bc = equality(&b, &c);
        let p = Address::symbolic(Variable(23));
        let q = Address::symbolic(Variable(24));
        let pq = StoredConditionTerm::address_equal(&p.clone(), &q.clone());
        let context = PureFactContext::new()
            .assume_condition_field(ab.clone(), true)
            .assume_condition_field(bc.clone(), true)
            .assume_condition_field(pq.clone(), true);
        assert!(context.equality_graph.are_offsets_equal(&a, &c));
        let translated_a = add(a.clone(), var(25));
        let translated_c = add(c.clone(), var(25));
        assert!(
            context
                .equality_graph
                .are_offsets_equal(&translated_a, &translated_c)
        );
        let restricted = context.restricted_to_stored_facts(&[(ab, true)], &[]);
        assert!(!restricted.equality_graph.are_offsets_equal(&a, &c));
        assert!(restricted.equality_graph.are_offsets_equal(&a, &b));
        let reversed = context.clone().assume_condition_field(bc, false);
        assert!(reversed.is_inconsistent());
        assert!(reversed.equality_graph.are_offsets_equal(&a, &c));
        assert!(context.equality_graph.are_offsets_equal(&a, &c));
    }

    #[test]
    fn complete_pointer_identity_tracks_symbolic_bounds_widths() {
        use crate::kernel::{Pointer, ProgramType, SubobjectBounds};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(942_001));
        use crate::kernel::test_terms as t;
        let width = t::int32_variable(942_002);
        let bounded = |width| {
            Pointer::new(pointer.clone(), ProgramType::Int32.ptr())
                .with_bounds(Some(SubobjectBounds::new(pointer.clone(), &width)))
        };
        let dynamic = bounded(width.clone());
        let four = bounded(t::int32_literal(4));
        let eight = bounded(t::int32_literal(8));
        let mut classes = TermClasses::default();
        assert!(!classes.pointer_values_equal(&dynamic, &four));
        classes.add_machine_equality(
            CarrierWidth::Bits32,
            [t::view(&width), t::view(&t::int32_literal(4))],
        );
        assert!(classes.pointer_values_equal(&dynamic, &four));
        assert!(!classes.pointer_values_equal(&dynamic, &eight));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/equality_graph/terms/tests.rs");
    }
}
