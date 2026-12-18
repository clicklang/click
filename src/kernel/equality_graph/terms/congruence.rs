//! Congruence signatures, not function evaluation or predicate search.
//! Curried application nodes have shallow keys and indexed parent uses. A late
//! operand merge therefore updates precisely the applications depending on it.
use super::*;
mod floats;
use crate::kernel::MachineCastSpelling;
use crate::kernel::MachineIntegerType;
use crate::kernel::WrittenPointerEquality;
use crate::kernel::equality_graph::AlgebraicOperand;
use crate::kernel::execution_value::storage_keys::AddressKey;
use crate::kernel::machine_integer::comparison::integer_comparison_field;
use crate::kernel::machine_integer::representation;
use crate::kernel::primitives::{ApplicationArgumentView, ApplicationSlot, WrittenWordSlot};
use crate::kernel::{
    BitvectorUnaryOp as U, CarrierWidth as W, ProgramType, ProgramValue, PureFunctionArgument as A,
    SharedPureApplication, StoredConditionTerm as C,
};
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::kernel::{FloatOperandView, KernelFloatType};
use crate::kernel::{IntegerComparisonOperator, MachineBinaryOp, SharedIntegerTerm};
pub(super) use floats::FloatHead;

enum CallInput<'a> {
    Captured(&'a SharedPureApplication),
    /// A call read from its kernel root: each argument is a root routed by
    /// its kind ([`RootArgumentMode`]).
    Root(&'a str, &'a [crate::kernel::KernelTerm]),
    WrittenMachine(&'a str, &'a [ApplicationSlot]),
    Words(&'a str, &'a [WrittenWordSlot]),
    WordRoots(&'a str, &'a [crate::kernel::KernelTerm]),
    Retained(
        &'a str,
        &'a [crate::kernel::KernelTerm],
        &'a [Option<crate::kernel::SharedMachineIntegerTerm>],
    ),
}

impl<'a> CallInput<'a> {
    fn name(&self) -> &'a str {
        match self {
            Self::Captured(application) => application.name(),
            Self::Retained(name, _, _)
            | Self::WrittenMachine(name, _)
            | Self::Words(name, _)
            | Self::WordRoots(name, _)
            | Self::Root(name, _) => name,
        }
    }

    fn arity(&self) -> usize {
        match self {
            Self::Captured(application) => application.arity(),
            Self::WrittenMachine(_, slots) => slots.len(),
            Self::Words(_, slots) => slots.len(),
            Self::Retained(_, roots, _) | Self::WordRoots(_, roots) => roots.len(),
            Self::Root(_, arguments) => arguments.len(),
        }
    }
}

/// Where an argument root sits, which fixes the descriptor its export would
/// have: a `-> Bool` call's argument, a typed machine call's argument (a
/// shared machine operand is its retained word), or a constructor field
/// (an algebraic field is not tagged, and an abstract value is its term).
#[derive(Clone, Copy, PartialEq, Eq)]
enum RootArgumentMode {
    Argument,
    Machine,
    Field,
}

/// A call argument read from its root, with the class its exported
/// descriptor would get: a machine root is its own operand at its width, a
/// pointer is its handle's written view, and an array reference is its
/// state's read key and element type over its pointer. `None` for any other
/// argument, which its root route exports alone.
enum RootCallArgument<'a> {
    Machine(
        ProgramType,
        MachineIntegerType,
        &'a crate::kernel::KernelTerm,
    ),
    Pointer(&'a crate::kernel::Pointer),
    Array(ArgumentTag, &'a crate::kernel::Pointer),
}

fn root_call_argument(root: &crate::kernel::KernelTerm) -> Option<RootCallArgument<'_>> {
    use crate::kernel::{KernelTermNode, KernelType, SharedPointer};
    if let KernelType::Program(ty) = root.ty()
        && let Some(format) = MachineIntegerType::from_program_type(*ty)
    {
        return (!root.requires_native_argument_input() && root.written_argument().is_none())
            .then_some(RootCallArgument::Machine(*ty, format, root));
    }
    if let KernelTermNode::ArrayReference { point, pointer } = root.node() {
        let view = pointer
            .pointer_payload()
            .and_then(SharedPointer::written_view)?;
        return Some(RootCallArgument::Array(
            ArgumentTag::Array(
                point.as_ref().map(ProgramPoint::congruence_read_key),
                root.ty().array_reference_element()?,
            ),
            view,
        ));
    }
    root.pointer_payload()
        .and_then(SharedPointer::written_view)
        .map(RootCallArgument::Pointer)
}

/// The census kind of a call argument that has no root route, by its root.
fn unrouted_argument_kind(root: &crate::kernel::KernelTerm) -> &'static str {
    use crate::kernel::{KernelTermNode as K, KernelType};
    match (root.ty(), root.node()) {
        (_, K::ProgramParameter { .. }) => "unrouted_argument_parameter",
        (KernelType::Bool | KernelType::Program(ProgramType::Bool), _) => "unrouted_argument_bool",
        (KernelType::Program(ty), _)
            if crate::kernel::KernelFloatType::from_program_type(*ty).is_some() =>
        {
            "unrouted_argument_float"
        }
        (KernelType::Program(ty), _) if MachineIntegerType::from_program_type(*ty).is_some() => {
            "unrouted_argument_machine"
        }
        (_, K::ArrayReference { .. }) => "unrouted_argument_array",
        _ if root.pointer_payload().is_some() => "unrouted_argument_pointer",
        _ => "unrouted_argument_other",
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ArgumentTag {
    Value(ProgramType),
    Word(Option<MachineIntegerType>),
    /// The array's read state, none for an array read at no state.
    Array(Option<crate::kernel::program_point::ReadKey>, ProgramType),
    Algebraic,
    ProvenanceRead(ReadKey),
    PointerBoundsRead(ReadKey),
    PointerRootBounds,
    PointerSubobjectBounds,
    PointerCallProvenance,
    PointerCallBounds,
    Integer,
    /// The element count of a slice-valued pure application, a projection
    /// of its identity as provenance and bounds are
    /// (`design/rust-slice-values.md`, step 2b-iii-b-ii).
    PointerCallCount,
}

fn pointer_domain_read_key(read: &crate::kernel::LoadedPointerView) -> ReadKey {
    read.point.congruence_read_key()
}

/// The result seen by congruence. A pointer call can be read at its
/// structured address or at the identity carrying its other projections.
/// Keeping those heads separate prevents an address alias from equating
/// the complete values.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ResultSort {
    PointerAddress,
    PointerIdentity,
    Bool,
    Integer,
    Float(KernelFloatType),
    Machine(W),
    /// A word call has no declared result width. Its observation is
    /// selected independently of each retained argument.
    Word(W),
    UnobservedWord,
    UnobservedMixed,
    Algebraic(crate::kernel::AlgebraicType),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::kernel::equality_graph) enum ConditionKind {
    Int32Eq,
    Int32Lt,
    Int32Le,
    Int32Gt,
    Int32Ge,
    Int32AddOverflow,
    UInt64Eq,
    Int64Lt,
    Int64Le,
    Int64Gt,
    Int64Ge,
    UInt64Lt,
    UInt64Le,
    UInt64Gt,
    UInt64Ge,
    AddressEq,
    PointerEq,
    OffsetEq,
    AlgebraicEq,
    IntegerEq,
    IntegerNe,
    IntegerLt,
    IntegerLe,
    IntegerGt,
    IntegerGe,
    UInt32Lt,
    UInt32Le,
    UInt32Gt,
    UInt32Ge,
    /// The logical equality of two `Bool` values (rule L-Eq).
    BoolEq,
    FloatIdentity(KernelFloatType),
    FloatCompare(KernelFloatType, crate::kernel::ComparisonOperator),
    /// A fact about a `Bool` value that is not a comparison: an
    /// application, a conditional or a read. Its truth is the annotation of
    /// the value's class, which can also arrive through an L-Eq merge.
    BoolValue,
}

enum Work<'a> {
    Application(CallInput<'a>, ResultSort),
    Algebraic(&'a crate::kernel::AlgebraicTerm),
    Integer(&'a crate::kernel::IntegerTerm),
    /// An Integer read from its root. Mathematical literals,
    /// variables and operations are interned from the root; other
    /// roots take their native reading as `Integer` does.
    IntegerRoot(&'a crate::kernel::KernelTerm),
    RememberInteger(crate::kernel::SharedIntegerTerm),
    Field(&'a crate::kernel::AlgebraicValue),
    Float(&'a crate::kernel::KernelTerm),
    RememberFloat(&'a crate::kernel::KernelTerm),
    CommonMachine(&'a crate::kernel::KernelTerm, W),
    RememberCommonMachine(&'a crate::kernel::KernelTerm, W),
    Argument(&'a A),
    CallArgument(ApplicationArgumentView<'a>),
    Word(&'a WrittenWordSlot),
    RootArgument(&'a crate::kernel::KernelTerm, RootArgumentMode),
    /// An algebraic value read from its root, memoized by storage key.
    AlgebraicRoot(&'a crate::kernel::KernelTerm),
    RememberAlgebraicRoot(crate::kernel::execution_value::storage_keys::AlgebraicStorageKey),
    Value(&'a ProgramValue),
    Pointer(&'a crate::kernel::Pointer),
    Wrap(ArgumentTag),
    Call(u64, usize),
}
// Read an Integer node from its root: literals, variables,
// operations, conditionals and matches; an observation of an exact
// written input or of a shared machine word, whose word the root
// holds; and an application whose arguments the root has captured.
// A root's identity is its content's, as its native reading's is. A
// fold, or an observation of an unshared word, still takes its
// native reading: its parts are walked borrowed from that reading.
// Choosing here keeps one work item, and one work unit, per node.
fn integer_work(root: &crate::kernel::KernelTerm) -> Work<'_> {
    use crate::kernel::KernelTermNode as K;
    let from_root = match root.node() {
        K::IntegerLiteral(_)
        | K::Variable(_)
        | K::IntegerOperation { .. }
        | K::If { .. }
        | K::Match(_) => true,
        K::MachineObservation { operand, .. } => {
            matches!(
                operand.node(),
                K::MachineObservationInput { exact: true, .. }
            ) || operand.is_shared_machine_operand()
        }
        K::Call { .. } => {
            root.integer_application().is_some() && root.captured_machine_application().is_some()
        }
        _ => false,
    };
    if from_root {
        Work::IntegerRoot(root)
    } else {
        Work::Integer(root.integer_native_compat().expect("Integer root"))
    }
}
// An algebraic argument formed from a root is read from that root;
// one formed from its old form is interned from it.
fn algebraic_argument_work(argument: &crate::kernel::AlgebraicArgument) -> Work<'_> {
    match argument.root() {
        Some(root) => Work::AlgebraicRoot(root),
        None => Work::Algebraic(argument),
    }
}
impl TermClasses {
    // This interner runs under the graph mutex. Select memory versions
    // before locking, since a cell-version walk can re-enter the graph.
    // Raw reads here retain their own state.
    pub(super) fn intern_algebraic(&mut self, term: &crate::kernel::AlgebraicTerm) -> u64 {
        self.intern_algebraic_operand(AlgebraicOperand::Written(term))
    }

    /// Intern an algebraic operand; a root is read from its root.
    pub(super) fn intern_algebraic_operand(&mut self, operand: AlgebraicOperand<'_>) -> u64 {
        self.intern_expression(match operand {
            AlgebraicOperand::Written(term) => Work::Algebraic(term),
            AlgebraicOperand::Root(root) => Work::AlgebraicRoot(root),
        })
    }

    pub(super) fn intern_integer(&mut self, term: &crate::kernel::IntegerTerm) -> u64 {
        self.intern_expression(Work::Integer(term))
    }

    /// Intern an Integer from its shared root, without building the native
    /// reading of a mathematical root or of its mathematical children.
    pub(super) fn intern_shared_integer(&mut self, term: &SharedIntegerTerm) -> u64 {
        self.intern_expression(integer_work(term.root()))
    }

    pub(in crate::kernel::equality_graph) fn add_integer_equality(
        &mut self,
        left: &SharedIntegerTerm,
        right: &SharedIntegerTerm,
    ) -> bool {
        let a = self.intern_shared_integer(left);
        let b = self.intern_shared_integer(right);
        self.register_pending_loads();
        self.join(MergeRule::IntegerEquality, (a, b))
    }

    /// Read an admitted observation through its carrier without exporting it.
    /// The caller retains the original Integer source for restriction/replay.
    pub(in crate::kernel::equality_graph) fn admit_observation_comparison(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView,
    ) -> bool {
        let mut next = Some(view.clone());
        let mut changed = false;
        while let Some(view) = next {
            next = view.cancelled_equality();
            changed = self.admit_observation_comparison_leaf(&view) || changed;
        }
        changed
    }

    fn admit_observation_comparison_leaf(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView,
    ) -> bool {
        use crate::kernel::machine_integer::Relation;
        if matches!(view.relation, Relation::Less | Relation::LessEqual)
            && let Some(widened) = view.widened()
        {
            return self.admit_observation_comparison(&widened);
        }
        let operands = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let (relation, truth) = match view.relation {
            Relation::Equal => (CompareRelation::Equal, true),
            Relation::NotEqual => (CompareRelation::Equal, false),
            Relation::Less => (CompareRelation::LessThan, true),
            Relation::LessEqual => (CompareRelation::LessEqual, true),
        };
        let format =
            if relation == CompareRelation::Equal && view.format == MachineIntegerType::UInt64 {
                MachineIntegerType::Int64
            } else {
                view.format
            };
        if relation == CompareRelation::Equal && truth {
            let width = Self::machine_comparison_width(format, relation, operands);
            let [left, right] = self.machine_classes(width, operands);
            self.join(MergeRule::MachineEquality, (left, right))
        } else {
            self.admit_machine_comparison(format, relation, operands, truth)
        }
    }

    /// Equality of Integers implies equality of their 32-bit residues.
    /// Visit only the rule's bounded Integer skeleton; machine observations
    /// register their existing shared graph, never a boxed expansion.
    pub(in crate::kernel::equality_graph) fn add_modular_integer_equality(
        &mut self,
        left: &crate::kernel::SharedIntegerTerm,
        right: &crate::kernel::SharedIntegerTerm,
    ) -> bool {
        let (mut remaining, mut observed) = (64, false);
        let mut pending = PendingUnions::default();
        let Some(left) =
            self.modular_integer_word32(left, &mut remaining, &mut observed, &mut pending)
        else {
            return false;
        };
        let Some(right) =
            self.modular_integer_word32(right, &mut remaining, &mut observed, &mut pending)
        else {
            return false;
        };
        if !observed {
            return false;
        }
        self.register_pending_loads();
        pending.push(MergeRule::Residue, (left, right));
        self.close_pending(pending)
    }

    fn intern_modular_constant(&mut self, bits: u32) -> u64 {
        self.intern_node(Node::Int32(MachineAtom::literal(
            MachineIntegerType::Int32,
            u128::from(bits),
        )))
    }

    fn modular_integer_word32(
        &mut self,
        term: &crate::kernel::SharedIntegerTerm,
        remaining: &mut usize,
        observed: &mut bool,
        pending: &mut PendingUnions,
    ) -> Option<u64> {
        use crate::kernel::IntegerNode as I;
        use crate::kernel::machine_integer::Operation;
        use num_traits::ToPrimitive;
        crate::instrumentation::record_deterministic_work(1);
        *remaining = remaining.checked_sub(1)?;
        Some(match term.node() {
            I::Machine(machine) if machine.ty().bits() == 32 => {
                *observed = true;
                self.intern_shared_machine(machine.arithmetic_root(), W::Bits32)
            }
            I::Constant(value) => {
                let modulus = num_bigint::BigInt::from(1u64 << 32);
                let residue = ((value % &modulus) + &modulus) % &modulus;
                self.intern_modular_constant(residue.to_u32()?)
            }
            I::Negate(inner) => {
                let inner = self.modular_integer_word32(&inner, remaining, observed, pending)?;
                let zero = self.intern_modular_constant(0);
                self.modular_word_operation(MachineBinaryOp::Subtract, zero, inner, pending)
            }
            _ => {
                let (operation, left, right) = Operation::of_shared(term)?;
                let left = self.modular_integer_word32(&left, remaining, observed, pending)?;
                let right = self.modular_integer_word32(&right, remaining, observed, pending)?;
                let op = match operation {
                    Operation::Add => MachineBinaryOp::Add,
                    Operation::Subtract => MachineBinaryOp::Subtract,
                    Operation::Multiply => MachineBinaryOp::Multiply,
                };
                self.modular_word_operation(op, left, right, pending)
            }
        })
    }

    /// The old residue map used folded word constructors. Preserve those
    /// identities in checking, using indexed graph nodes rather than exporting
    /// operands. Cancellation follows one smaller operation at a time and memoizes
    /// every visited pair, including shared prefixes across admissions.
    fn modular_word_operation(
        &mut self,
        op: MachineBinaryOp,
        mut left: u64,
        mut right: u64,
        pending: &mut PendingUnions,
    ) -> u64 {
        use MachineBinaryOp::{Add, Multiply, Subtract};
        let mut visited = Vec::new();
        let result = loop {
            crate::instrumentation::record_deterministic_work(1);
            let key = (op, left, right);
            // Keep the structural operation connected to its folded result.
            // These are checking equalities, never replacement stored terms.
            let raw = self.intern_node(if op == Add {
                Node::Int32Add(left, right)
            } else {
                Node::Int32Binary(
                    Int32Binary::Other(MachineIntegerType::Int32, op),
                    left,
                    right,
                )
            });
            if let Some(&known) = self.modular_word_operations.get(&key) {
                pending.push(MergeRule::Residue, (raw, known));
                break known;
            }
            visited.push((key, raw));
            let constant = |id| {
                self.int32_constants
                    .get(&self.root(id))
                    .copied()
                    .map(|v| v as u32)
            };
            let (a, b) = (constant(left), constant(right));
            if let (Some(a), Some(b)) = (a, b) {
                let bits = match op {
                    Add => a.wrapping_add(b),
                    Subtract => a.wrapping_sub(b),
                    Multiply => a.wrapping_mul(b),
                    _ => unreachable!(),
                };
                break self.intern_modular_constant(bits);
            }
            let addition = |id| match self.applications.get(&id) {
                Some(Application::Int32Add(a, b)) => Some((*a, *b)),
                _ => None,
            };
            let subtraction = |id| match self.applications.get(&id) {
                Some(Application::Int32Binary(
                    Int32Binary::Other(MachineIntegerType::Int32, Subtract),
                    a,
                    b,
                )) => Some((*a, *b)),
                _ => None,
            };
            match op {
                Add => {
                    if b == Some(0) {
                        break left;
                    }
                    if a == Some(0) {
                        break right;
                    }
                    if let Some((base, removed)) = subtraction(right)
                        && removed == left
                    {
                        break base;
                    }
                    if let Some((base, removed)) = subtraction(left)
                        && removed == right
                    {
                        break base;
                    }
                    let mut cancelled = None;
                    for (negation, sum) in [(left, right), (right, left)] {
                        if let (Some((zero, removed)), Some((a, b))) =
                            (subtraction(negation), addition(sum))
                            && constant(zero) == Some(0)
                        {
                            if removed == a {
                                cancelled = Some(b);
                            }
                            if removed == b {
                                cancelled = Some(a);
                            }
                        }
                    }
                    if let Some(id) = cancelled {
                        break id;
                    }
                }
                Subtract => {
                    if b == Some(0) {
                        break left;
                    }
                    if left == right {
                        break self.intern_modular_constant(0);
                    }
                    let (l, r) = (addition(left), addition(right));
                    if let (Some((a, b)), Some((c, d))) = (l, r) {
                        let next = if a == c {
                            Some((b, d))
                        } else if a == d {
                            Some((b, c))
                        } else if b == c {
                            Some((a, d))
                        } else if b == d {
                            Some((a, c))
                        } else {
                            None
                        };
                        if let Some((a, b)) = next {
                            left = a;
                            right = b;
                            continue;
                        }
                    }
                    if let Some((a, b)) = l {
                        if a == right {
                            break b;
                        }
                        if b == right {
                            break a;
                        }
                    }
                    if let Some((a, b)) = r {
                        let remaining = if a == left {
                            Some(b)
                        } else if b == left {
                            Some(a)
                        } else {
                            None
                        };
                        if let Some(remaining) = remaining {
                            left = self.intern_modular_constant(0);
                            right = remaining;
                            continue;
                        }
                    }
                }
                Multiply => {
                    if a == Some(0) || b == Some(0) {
                        break self.intern_modular_constant(0);
                    }
                    if a == Some(1) {
                        break right;
                    }
                    if b == Some(1) {
                        break left;
                    }
                }
                _ => unreachable!(),
            }
            break self.intern_node(if op == Add {
                Node::Int32Add(left, right)
            } else {
                Node::Int32Binary(
                    Int32Binary::Other(MachineIntegerType::Int32, op),
                    left,
                    right,
                )
            });
        };
        for (key, raw) in visited {
            self.modular_word_operations.insert(key, result);
            pending.push(MergeRule::Residue, (raw, result));
        }
        result
    }

    pub(in crate::kernel::equality_graph) fn are_integer_equal(
        &mut self,
        left: &crate::kernel::IntegerTerm,
        right: &crate::kernel::IntegerTerm,
    ) -> bool {
        let a = self.intern_integer(left);
        let b = self.intern_integer(right);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    pub(in crate::kernel::equality_graph) fn are_shared_integer_equal(
        &mut self,
        left: &SharedIntegerTerm,
        right: &SharedIntegerTerm,
    ) -> bool {
        let a = self.intern_shared_integer(left);
        let b = self.intern_shared_integer(right);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    pub(super) fn intern_pointer_call(&mut self, application: &SharedPureApplication) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Captured(application),
            ResultSort::PointerAddress,
        ))
    }

    pub(super) fn intern_pointer_call_identity(
        &mut self,
        application: &SharedPureApplication,
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Captured(application),
            ResultSort::PointerIdentity,
        ))
    }

    pub(super) fn intern_captured_machine_call(
        &mut self,
        application: &SharedPureApplication,
        width: W,
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Captured(application),
            ResultSort::Machine(width),
        ))
    }

    pub(super) fn intern_word_roots(
        &mut self,
        name: &str,
        roots: &[crate::kernel::KernelTerm],
        width: W,
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::WordRoots(name, roots),
            ResultSort::Word(width),
        ))
    }
    pub(super) fn intern_word_call(
        &mut self,
        name: &str,
        slots: &[WrittenWordSlot],
        width: W,
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Words(name, slots),
            ResultSort::Word(width),
        ))
    }

    pub(super) fn intern_written_machine_call(
        &mut self,
        name: &str,
        slots: &[ApplicationSlot],
        width: W,
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::WrittenMachine(name, slots),
            ResultSort::Machine(width),
        ))
    }

    pub(super) fn intern_retained_machine_call(
        &mut self,
        name: &str,
        arguments: &[crate::kernel::KernelTerm],
        width: W,
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Root(name, arguments),
            ResultSort::Machine(width),
        ))
    }

    /// A complete pointer is determined by its allocation origin, bounds,
    /// numerical address and optional count. The declared pointee type is
    /// part of the enclosing term, as for `Pointer::identity`.
    fn intern_pointer_argument(&mut self, pointer: &crate::kernel::Pointer) -> u64 {
        let address = self.numeric_address(pointer.address());
        // Address, allocation origin and selected bounds are
        // distinct congruence operands. Only a complete value
        // equality merges the latter two domains.
        let root = self.provenance_node(pointer.provenance());
        let bounds = self.bounds_node(pointer);
        // A wide pointer's element count is one more
        // operand, so equal counts are congruent.
        let count = pointer
            .shared()
            .element_count_root()
            .map(|root| self.intern_shared_machine(root, crate::kernel::CarrierWidth::Bits64));
        let head = self.intern_node(Node::PointerConstructor {
            wide: count.is_some(),
        });
        let node = self.intern_node(Node::Apply(head, root));
        let node = self.intern_node(Node::Apply(node, bounds));
        let mut node = self.intern_node(Node::Apply(node, address));
        if let Some(count) = count {
            node = self.intern_node(Node::Apply(node, count));
        }
        self.retain_pointer_value(node, pointer.clone());
        node
    }

    fn algebraic_root_class(
        &self,
        key: &crate::kernel::execution_value::storage_keys::AlgebraicStorageKey,
    ) -> Option<u64> {
        self.algebraic_root_classes
            .get(&key.fingerprint())?
            .iter()
            .find(|(candidate, _)| candidate == key)
            .map(|(_, class)| *class)
    }

    fn remember_algebraic_root(
        &mut self,
        key: crate::kernel::execution_value::storage_keys::AlgebraicStorageKey,
        class: u64,
    ) {
        let fingerprint = key.fingerprint();
        let mut bucket = self
            .algebraic_root_classes
            .get(&fingerprint)
            .cloned()
            .unwrap_or_default();
        bucket.push((key, class));
        self.algebraic_root_classes.insert(fingerprint, bucket);
    }

    /// [`Self::intern_bool_call`] for a `-> Bool` call read from its root,
    /// each argument routed by its kind.
    fn intern_root_bool_call(
        &mut self,
        name: &str,
        arguments: &[crate::kernel::KernelTerm],
    ) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Root(name, arguments),
            ResultSort::Bool,
        ))
    }

    pub(super) fn intern_bool_call(&mut self, application: &SharedPureApplication) -> u64 {
        self.intern_expression(Work::Application(
            CallInput::Captured(application),
            ResultSort::Bool,
        ))
    }

    pub(super) fn intern_observation_round_trip(
        &mut self,
        format: MachineIntegerType,
        operand: u64,
    ) -> u64 {
        let observe = self.intern_node(Node::IntegerOperation(IntegerOperation::Observe(format)));
        let observed = self.intern_node(Node::Apply(observe, operand));
        let convert = self.intern_node(Node::IntegerToMachine(format));
        let converted = self.intern_node(Node::Apply(convert, observed));
        self.join(MergeRule::ObservationRoundTrip, (converted, operand));
        converted
    }

    /// Every conditional is the same typed, ordered application. Its guard
    /// participates in congruence even when its truth cannot be decided.
    pub(super) fn choice_head(
        &mut self,
        sort: ResultSort,
        guard: &crate::kernel::KernelTerm,
    ) -> u64 {
        let guard = self
            .bool_operand_node(crate::kernel::BooleanOperandView::Shared(guard))
            .unwrap_or_else(|| {
                let id = self.intern_node(Node::Guard(guard.id()));
                self.shared_boolean_classes
                    .insert(guard.id(), (guard.clone(), id));
                id
            });
        let head = self.intern_node(Node::Choice(sort));
        self.intern_node(Node::Apply(head, guard))
    }

    fn function_head(&mut self, result: ResultSort, name: &str, arity: usize) -> u64 {
        self.intern_node(Node::Function(result, Arc::from(name), arity))
    }

    fn intern_expression(&mut self, first: Work<'_>) -> u64 {
        let mut pending = vec![first];
        // Shared Integer children form a DAG: process each selected node once,
        // including when a source uses the same large child twice.
        let mut integer_values = std::collections::BTreeMap::new();
        let mut values = Vec::new();
        while let Some(work) = pending.pop() {
            // Preserve existing scalar work accounting; new argument/call
            // nodes are charged once each, like the old wide traversal.
            crate::instrumentation::record_deterministic_work(1);
            let node = match work {
                Work::Application(application, result) => {
                    let arity = application.arity();
                    let mode = if matches!(result, ResultSort::Machine(_)) {
                        RootArgumentMode::Machine
                    } else {
                        RootArgumentMode::Argument
                    };
                    let head = self.function_head(result, application.name(), arity);
                    pending.push(Work::Call(head, arity));
                    match application {
                        CallInput::Root(_, arguments) => pending.extend(
                            arguments
                                .iter()
                                .rev()
                                .map(|root| Work::RootArgument(root, mode)),
                        ),
                        CallInput::Captured(call) => {
                            pending.extend(call.argument_views().rev().map(Work::CallArgument))
                        }
                        CallInput::Retained(_, roots, carriers) => {
                            for (argument, carrier) in roots.iter().zip(carriers).rev() {
                                match carrier {
                                    Some(value) => {
                                        pending.push(Work::Wrap(ArgumentTag::Value(
                                            value.ty().program_type(),
                                        )));
                                        pending.push(Work::CommonMachine(
                                            value.arithmetic_root(),
                                            W::native(value.ty()),
                                        ));
                                    }
                                    None => pending.push(Work::RootArgument(
                                        argument,
                                        RootArgumentMode::Argument,
                                    )),
                                }
                            }
                        }
                        CallInput::WordRoots(_, roots) => {
                            for root in roots.iter().rev() {
                                let crate::kernel::KernelType::Program(ty) = root.ty() else {
                                    unreachable!("word argument")
                                };
                                let format = MachineIntegerType::from_program_type(*ty)
                                    .expect("machine word");
                                pending.push(Work::Wrap(ArgumentTag::Word(Some(format))));
                                pending.push(Work::CommonMachine(root, W::native(format)));
                            }
                        }
                        CallInput::Words(_, slots) => {
                            pending.extend(slots.iter().rev().map(Work::Word))
                        }
                        CallInput::WrittenMachine(_, slots) => {
                            pending.extend(slots.iter().rev().map(|slot| {
                                Work::CallArgument(match slot {
                                    ApplicationSlot::Scalar { producer, .. } => {
                                        ApplicationArgumentView::Scalar(producer)
                                    }
                                    ApplicationSlot::Input(input) => {
                                        ApplicationArgumentView::Descriptor(input)
                                    }
                                })
                            }))
                        }
                    }
                    continue;
                }
                Work::RememberInteger(term) => {
                    // Register literal identities as equalities, retaining the
                    // original operation node and its source spelling. The
                    // operation and its literal operands are read from the
                    // root; no Integer compatibility output is built.
                    use crate::kernel::KernelIntegerOperator as Op;
                    let value = *values.last().expect("Integer value");
                    let operation = match term.root().node() {
                        crate::kernel::KernelTermNode::IntegerOperation {
                            operator,
                            arguments,
                        } => Some((*operator, arguments.as_slice())),
                        _ => None,
                    };
                    fn literal(root: &crate::kernel::KernelTerm) -> Option<&num_bigint::BigInt> {
                        match root.node() {
                            crate::kernel::KernelTermNode::IntegerLiteral(number) => Some(number),
                            _ => None,
                        }
                    }
                    let zero = |root: &crate::kernel::KernelTerm| {
                        literal(root).is_some_and(|n| n == &0.into())
                    };
                    let one = |root: &crate::kernel::KernelTerm| {
                        literal(root).is_some_and(|n| n == &1.into())
                    };
                    let child = |root: &crate::kernel::KernelTerm| {
                        crate::kernel::SharedIntegerTerm::from_root(root.clone())
                    };
                    let equivalent = match operation {
                        Some((Op::Add, [a, b])) if zero(b) => Some(a),
                        Some((Op::Add, [a, b])) if zero(a) => Some(b),
                        Some((Op::Subtract, [a, b])) if zero(b) => Some(a),
                        Some((Op::Multiply, [a, b])) if zero(a) || one(b) => Some(a),
                        Some((Op::Multiply, [a, b])) if zero(b) || one(a) => Some(b),
                        _ => None,
                    };
                    if let Some(other) =
                        equivalent.and_then(|root| integer_values.get(&child(root)))
                    {
                        self.join(MergeRule::IntegerIdentity, (value, *other));
                    }
                    // The same identities for an operand whose class holds the
                    // literal now or learns it later.
                    let identity = match operation {
                        Some((Op::Add, [a, b])) => Some((IntegerOperation::Add, a, b)),
                        Some((Op::Subtract, [a, b])) => Some((IntegerOperation::Subtract, a, b)),
                        Some((Op::Multiply, [a, b])) => Some((IntegerOperation::Multiply, a, b)),
                        _ => None,
                    };
                    if let Some((operation, a, b)) = identity
                        && let (Some(a), Some(b)) = (
                            integer_values.get(&child(a)).copied(),
                            integer_values.get(&child(b)).copied(),
                        )
                        && let Some(union) = self.register_integer_identity(value, operation, a, b)
                    {
                        self.join(MergeRule::IntegerIdentity, union);
                    }
                    // Surface writes a negative literal as one constant, while
                    // theorem substitution retains Negate(Constant). Connect
                    // these spellings without rewriting either stored term or
                    // evaluating symbolic arithmetic beneath a negation.
                    if let Some((Op::Negate, [operand])) = operation
                        && let Some(number) = literal(operand)
                    {
                        crate::instrumentation::record_deterministic_work(
                            number.bits() as usize + 1,
                        );
                        let literal = self.intern_node(Node::IntegerAtom(
                            crate::kernel::IntegerTerm::Constant(-number).into(),
                        ));
                        self.join(MergeRule::IntegerIdentity, (value, literal));
                    }
                    integer_values.insert(term, value);
                    continue;
                }
                Work::IntegerRoot(root) => {
                    use crate::kernel::KernelIntegerOperator as Op;
                    use crate::kernel::KernelTermNode as K;
                    let shared = SharedIntegerTerm::from_root(root.clone());
                    if let Some(value) = integer_values.get(&shared) {
                        values.push(*value);
                        continue;
                    }
                    pending.push(Work::RememberInteger(shared.clone()));
                    match root.node() {
                        K::IntegerOperation {
                            operator,
                            arguments,
                        } => {
                            let operation = match operator {
                                Op::Negate => IntegerOperation::Negate,
                                Op::Add => IntegerOperation::Add,
                                Op::Subtract => IntegerOperation::Subtract,
                                Op::Multiply => IntegerOperation::Multiply,
                                Op::TruncatingQuotient => IntegerOperation::Quotient,
                                Op::TruncatingRemainder => IntegerOperation::Remainder,
                            };
                            let head = self.intern_node(Node::IntegerOperation(operation));
                            pending.push(Work::Call(head, arguments.len()));
                            pending.extend(arguments.iter().rev().map(integer_work));
                            continue;
                        }
                        K::IntegerLiteral(value) => {
                            let literal = self.intern_node(Node::IntegerAtom(shared));
                            if value == &0.into() {
                                self.record_integer_unit_literal(literal, IntegerUnit::Zero);
                            } else if value == &1.into() {
                                self.record_integer_unit_literal(literal, IntegerUnit::One);
                            }
                            values.push(literal);
                            continue;
                        }
                        K::MachineObservation { format, operand } => {
                            let (ty, root) = match operand.node() {
                                K::MachineObservationInput { observation, .. } => {
                                    (observation.ty(), observation.arithmetic_root())
                                }
                                _ => (*format, operand),
                            };
                            let head = self
                                .intern_node(Node::IntegerOperation(IntegerOperation::Observe(ty)));
                            pending.push(Work::Call(head, 1));
                            pending.push(Work::CommonMachine(root, W::of_machine_type(ty)));
                            continue;
                        }
                        K::Call { .. } => {
                            let application = root
                                .captured_machine_application()
                                .expect("captured Integer application");
                            pending.push(Work::Application(
                                CallInput::Captured(application),
                                ResultSort::Integer,
                            ));
                            continue;
                        }
                        K::If {
                            arguments: [guard, yes, no],
                        } => {
                            let head = self.choice_head(ResultSort::Integer, guard);
                            pending.push(Work::Call(head, 2));
                            pending.push(integer_work(no));
                            pending.push(integer_work(yes));
                            continue;
                        }
                        // As the native match arm: filed under its
                        // scrutinee's class.
                        K::Match(_) => {
                            let node = self.intern_node(Node::IntegerAtom(shared.clone()));
                            self.queue_constructor_match(
                                node,
                                root.clone(),
                                super::MatchCarrier::Integer,
                            );
                            values.push(node);
                            continue;
                        }
                        _ => Node::IntegerAtom(shared),
                    }
                }
                Work::Integer(term) => {
                    use crate::kernel::IntegerTerm as I;
                    let shared = crate::kernel::SharedIntegerTerm::intern(term.clone());
                    if let Some(value) = integer_values.get(&shared) {
                        values.push(*value);
                        continue;
                    }
                    pending.push(Work::RememberInteger(shared.clone()));
                    let binary = match term {
                        I::Add(a, b) => Some((IntegerOperation::Add, a, b)),
                        I::Subtract(a, b) => Some((IntegerOperation::Subtract, a, b)),
                        I::Multiply(a, b) => Some((IntegerOperation::Multiply, a, b)),
                        I::TruncatingQuotient(a, b) => Some((IntegerOperation::Quotient, a, b)),
                        I::TruncatingRemainder(a, b) => Some((IntegerOperation::Remainder, a, b)),
                        _ => None,
                    };
                    if let Some((op, a, b)) = binary {
                        let head = self.intern_node(Node::IntegerOperation(op));
                        pending.push(Work::Call(head, 2));
                        pending.push(integer_work(b.root()));
                        pending.push(integer_work(a.root()));
                        continue;
                    }
                    match term {
                        I::Constant(value) => {
                            let literal = self.intern_node(Node::IntegerAtom(shared));
                            if value == &0.into() {
                                self.record_integer_unit_literal(literal, IntegerUnit::Zero);
                            } else if value == &1.into() {
                                self.record_integer_unit_literal(literal, IntegerUnit::One);
                            }
                            values.push(literal);
                            continue;
                        }
                        I::Machine(value) => {
                            let head = self.intern_node(Node::IntegerOperation(
                                IntegerOperation::Observe(value.ty()),
                            ));
                            pending.push(Work::Call(head, 1));
                            pending.push(Work::CommonMachine(
                                value.arithmetic_root(),
                                W::of_machine_type(value.ty()),
                            ));
                            continue;
                        }
                        I::Negate(value) => {
                            let head =
                                self.intern_node(Node::IntegerOperation(IntegerOperation::Negate));
                            pending.push(Work::Call(head, 1));
                            pending.push(integer_work(value.root()));
                            continue;
                        }
                        I::PureFunctionApplication(application) => {
                            pending.push(Work::Application(
                                CallInput::Captured(application),
                                ResultSort::Integer,
                            ));
                            continue;
                        }
                        I::RangeFold {
                            index,
                            initial,
                            accumulator,
                            item,
                            body,
                        } => {
                            // Keep the bound body opaque and exact. Endpoints
                            // and initial value are outside its binding scope,
                            // so ordinary congruence applies to those children.
                            let head = self.intern_node(Node::IntegerFold(
                                index.machine_item_type(),
                                *accumulator,
                                *item,
                                body.clone(),
                            ));
                            pending.push(Work::Call(head, 3));
                            pending.push(integer_work(initial.root()));
                            match index {
                                crate::kernel::IntegerRangeFoldIndex::Int32 { start, end } => {
                                    pending.push(Work::CommonMachine(
                                        end.machine_operand().arithmetic_root(),
                                        W::Bits32,
                                    ));
                                    pending.push(Work::CommonMachine(
                                        start.machine_operand().arithmetic_root(),
                                        W::Bits32,
                                    ));
                                }
                                crate::kernel::IntegerRangeFoldIndex::UInt64 { start, end } => {
                                    pending.push(Work::CommonMachine(
                                        end.machine_operand().arithmetic_root(),
                                        W::Bits64,
                                    ));
                                    pending.push(Work::CommonMachine(
                                        start.machine_operand().arithmetic_root(),
                                        W::Bits64,
                                    ));
                                }
                                crate::kernel::IntegerRangeFoldIndex::Integer { start, end } => {
                                    pending.push(integer_work(end.root()));
                                    pending.push(integer_work(start.root()));
                                }
                            }
                            continue;
                        }
                        // A match is filed under its scrutinee's class, to
                        // join its taken arm once that class holds a
                        // constructor.
                        I::AlgebraicMatch { .. } => {
                            let node = self.intern_node(Node::IntegerAtom(shared.clone()));
                            let matched =
                                crate::kernel::KernelTermImport::default().integer(&shared);
                            self.queue_constructor_match(
                                node,
                                matched,
                                super::MatchCarrier::Integer,
                            );
                            values.push(node);
                            continue;
                        }
                        I::If {
                            condition,
                            then_term,
                            else_term,
                        } => {
                            let head = self.choice_head(
                                ResultSort::Integer,
                                condition.root().expect("condition root"),
                            );
                            pending.push(Work::Call(head, 2));
                            pending.push(integer_work(else_term.root()));
                            pending.push(integer_work(then_term.root()));
                            continue;
                        }
                        _ => Node::IntegerAtom(shared),
                    }
                }
                Work::Algebraic(term) => {
                    use crate::kernel::AlgebraicTermNode as N;
                    let ty = term.algebraic_type.clone();
                    match &term.node {
                        N::Variable(variable) => Node::AlgebraicVariable(ty, *variable),
                        N::Constructor { variant, fields } => {
                            let head = self.intern_node(Node::AlgebraicConstructor(
                                ty,
                                variant.clone(),
                                fields.len(),
                            ));
                            pending.push(Work::Call(head, fields.len()));
                            pending.extend(fields.iter().rev().map(Work::Field));
                            continue;
                        }
                        N::PureFunctionApplication { name, arguments } => {
                            let head = self.function_head(
                                ResultSort::Algebraic(ty),
                                name,
                                arguments.len(),
                            );
                            pending.push(Work::Call(head, arguments.len()));
                            pending.extend(arguments.iter().rev().map(Work::Argument));
                            continue;
                        }
                        N::MemoryLoad {
                            point: memory,
                            pointer,
                        } => {
                            let head = self.intern_node(Node::AlgebraicMemoryRead(
                                ty.clone(),
                                memory.congruence_read_key(),
                            ));
                            let address = self.numeric_address(pointer);
                            Node::Apply(head, address)
                        }
                        // Match binds payload variables. Do not equate bodies
                        // by a signature that would forget their binding scope.
                        N::Match { .. } => {
                            let node = self.algebraic_atom(ty, A::algebraic(term.clone()));
                            if let Some(matched) = crate::kernel::KernelMatch::import_algebraic(
                                &mut crate::kernel::KernelTermImport::default(),
                                term,
                            ) {
                                self.queue_constructor_match(
                                    node,
                                    matched.into_term(),
                                    super::MatchCarrier::Algebraic,
                                );
                            }
                            values.push(node);
                            continue;
                        }
                        N::If {
                            condition,
                            then_term,
                            else_term,
                        } => {
                            let head = self.choice_head(
                                ResultSort::Algebraic(ty),
                                condition.root().expect("condition root"),
                            );
                            pending.push(Work::Call(head, 2));
                            pending.push(Work::Algebraic(else_term));
                            pending.push(Work::Algebraic(then_term));
                            continue;
                        }
                    }
                }
                Work::Field(field) => {
                    use crate::kernel::AlgebraicValue as V;
                    match field {
                        // A value of an abstract type is its algebraic term,
                        // so a field holding one is congruent with a field
                        // holding an equal one.
                        V::Program(ProgramValue::Parameter(term)) => {
                            pending.push(Work::Algebraic(term))
                        }
                        V::Program(value) => pending.push(Work::Value(value)),
                        V::Algebraic(term) => pending.push(Work::Algebraic(term)),
                        V::Integer(term) => {
                            pending.push(Work::Wrap(ArgumentTag::Integer));
                            pending.push(Work::Integer(term));
                        }
                    }
                    continue;
                }
                Work::Float(root) => {
                    self.register_float(root, &mut pending, &mut values);
                    continue;
                }
                Work::RememberFloat(root) => {
                    self.shared_float_classes.insert(
                        root.id(),
                        (root.clone(), *values.last().expect("float value")),
                    );
                    continue;
                }
                Work::CommonMachine(root, width) => {
                    if let Some((_, class)) = self.shared_machine_classes.get(&(root.id(), width)) {
                        values.push(*class);
                        continue;
                    }
                    // Retain the shared class memo while keeping mixed calls
                    // and their typed arguments on the same worklist.
                    if let crate::kernel::KernelTermNode::MachineWordCall { name, arguments } =
                        root.node()
                    {
                        pending.push(Work::RememberCommonMachine(root, width));
                        pending.push(Work::Application(
                            CallInput::WordRoots(name, arguments),
                            ResultSort::Word(width),
                        ));
                        continue;
                    }
                    if let Some((name, slots)) = root.node().written_word_slots() {
                        pending.push(Work::RememberCommonMachine(root, width));
                        pending.push(Work::Application(
                            CallInput::Words(name, slots),
                            ResultSort::Word(width),
                        ));
                        continue;
                    }
                    let call = match root.node().written_word_slot() {
                        Some(WrittenWordSlot::MixedCall(call)) => {
                            let (name, slots) = call.parts();
                            Some(CallInput::WrittenMachine(name, slots))
                        }
                        _ => root
                            .captured_machine_application()
                            .map(CallInput::Captured)
                            .or_else(|| match root.node() {
                                crate::kernel::KernelTermNode::Call { name, arguments } => {
                                    Some(CallInput::Root(name, arguments))
                                }
                                _ => None,
                            }),
                    };
                    if let Some(call) = call {
                        pending.push(Work::RememberCommonMachine(root, width));
                        pending.push(Work::Application(call, ResultSort::Machine(width)));
                    } else {
                        values.push(self.intern_shared_machine(root, width));
                    }
                    continue;
                }
                Work::RememberCommonMachine(root, width) => {
                    let class = *values.last().expect("registered machine call");
                    self.remember_shared_machine(root, width, class);
                    continue;
                }
                Work::Word(slot) => {
                    match slot {
                        WrittenWordSlot::Read(read, _) => {
                            // A selected read already has a version and a
                            // decoding. Do not materialize its output slot.
                            pending.push(Work::Wrap(ArgumentTag::Word(None)));
                            values.push(self.intern_selected_read(read));
                            continue;
                        }
                        WrittenWordSlot::Float(root) => {
                            pending.push(Work::Wrap(ArgumentTag::Value(
                                FloatOperandView::Shared(root).format().program_type(),
                            )));
                            pending.push(Work::Float(root));
                            continue;
                        }
                        WrittenWordSlot::Call(call) => {
                            let (name, slots) = call.parts();
                            pending.push(Work::Application(
                                CallInput::Words(name, slots),
                                ResultSort::UnobservedWord,
                            ));
                            continue;
                        }
                        WrittenWordSlot::MixedCall(call) => {
                            let (name, slots) = call.parts();
                            pending.push(Work::Application(
                                CallInput::WrittenMachine(name, slots),
                                ResultSort::UnobservedMixed,
                            ));
                            continue;
                        }
                        _ => {}
                    }
                    let (format, view) = slot.argument();
                    let crate::kernel::MachineOperandView::Shared(root) = view;
                    let width = format
                        .map(W::native)
                        .or_else(|| view.root_width())
                        .or_else(|| {
                            let crate::kernel::KernelType::Program(ty) = root.ty() else {
                                return None;
                            };
                            MachineIntegerType::from_program_type(*ty).map(W::native)
                        })
                        .expect("retained machine argument");
                    pending.push(Work::Wrap(ArgumentTag::Word(format)));
                    pending.push(Work::CommonMachine(root, width));
                    continue;
                }
                Work::CallArgument(argument) => {
                    match argument {
                        ApplicationArgumentView::Scalar(producer)
                            if !producer.is_pointer_integer()
                                && let Some(format) = MachineIntegerType::from_program_type(
                                    producer.program_type(),
                                )
                                && let Some(root) = producer.written_operand_root() =>
                        {
                            pending.push(Work::Wrap(ArgumentTag::Value(format.program_type())));
                            pending.push(Work::CommonMachine(root, W::of_machine_type(format)));
                        }
                        ApplicationArgumentView::Scalar(producer) => {
                            pending.push(Work::Value(producer.old_form()));
                        }
                        ApplicationArgumentView::Descriptor(argument) => {
                            pending.push(Work::Argument(argument));
                        }
                    }
                    continue;
                }
                Work::Argument(argument) => {
                    match argument {
                        crate::kernel::program_argument!(value) => pending.push(Work::Value(value)),
                        A::SharedMachine(crate::kernel::MachineCallArgument(value)) => {
                            let width = W::of_machine_type(value.ty());
                            pending.push(Work::Wrap(ArgumentTag::Value(value.ty().program_type())));
                            pending.push(Work::CommonMachine(value.arithmetic_root(), width));
                        }
                        A::Algebraic(term) => {
                            pending.push(Work::Wrap(ArgumentTag::Algebraic));
                            pending.push(algebraic_argument_work(term));
                        }
                        A::Integer(term) => {
                            pending.push(Work::Wrap(ArgumentTag::Integer));
                            pending.push(integer_work(term.root()));
                        }
                        A::ArrayRef {
                            point,
                            pointer,
                            element_type,
                        } => {
                            pending.push(Work::Wrap(ArgumentTag::Array(
                                point.as_ref().map(ProgramPoint::congruence_read_key),
                                *element_type,
                            )));
                            pending.push(Work::Value(pointer));
                        }
                    }
                    continue;
                }
                Work::RootArgument(root, mode) => {
                    use crate::kernel::{KernelTermNode as K, KernelType};
                    // Each argument's route is fixed by its kind. A kind with
                    // no root route exports this argument alone.
                    if mode == RootArgumentMode::Machine
                        && let KernelType::Program(ty) = root.ty()
                        && let Some(format) = MachineIntegerType::from_program_type(*ty)
                        && root.is_shared_machine_operand()
                    {
                        // Register the supplied root directly. An address can
                        // share its identity with a written operand that has
                        // no shared root of its own.
                        pending.push(Work::Wrap(ArgumentTag::Value(*ty)));
                        pending.push(Work::CommonMachine(root, W::of_machine_type(format)));
                        continue;
                    }
                    // A root holding a written argument is read as that
                    // argument, as its export is.
                    if let Some(argument) = root.written_argument() {
                        if mode != RootArgumentMode::Field {
                            pending.push(Work::Argument(argument));
                            continue;
                        }
                        match argument {
                            crate::kernel::program_argument!(ProgramValue::Parameter(term)) => {
                                pending.push(Work::Algebraic(term))
                            }
                            crate::kernel::program_argument!(value) => {
                                pending.push(Work::Value(value))
                            }
                            A::Algebraic(term) => pending.push(algebraic_argument_work(term)),
                            A::Integer(term) => {
                                pending.push(Work::Wrap(ArgumentTag::Integer));
                                pending.push(integer_work(term.root()));
                            }
                            A::SharedMachine(_) | A::ArrayRef { .. } => {
                                unreachable!("constructor field descriptor")
                            }
                        }
                        continue;
                    }
                    let tagged = mode != RootArgumentMode::Field;
                    if matches!(root.ty(), KernelType::Algebraic(_)) {
                        if tagged {
                            pending.push(Work::Wrap(ArgumentTag::Algebraic));
                        }
                        pending.push(Work::AlgebraicRoot(root));
                        continue;
                    }
                    if mode == RootArgumentMode::Field
                        && let K::ProgramParameter { operand } = root.node()
                    {
                        pending.push(Work::AlgebraicRoot(operand));
                        continue;
                    }
                    if root.ty() == &KernelType::Integer {
                        pending.push(Work::Wrap(ArgumentTag::Integer));
                        pending.push(integer_work(root));
                        continue;
                    }
                    if let Some(value) = FloatOperandView::from_shared(root) {
                        pending.push(Work::Wrap(ArgumentTag::Value(
                            value.format().program_type(),
                        )));
                        pending.push(Work::Float(root));
                        continue;
                    }
                    match root_call_argument(root) {
                        Some(RootCallArgument::Machine(ty, format, root)) => {
                            pending.push(Work::Wrap(ArgumentTag::Value(ty)));
                            pending.push(Work::CommonMachine(root, W::of_machine_type(format)));
                        }
                        Some(RootCallArgument::Pointer(pointer)) => {
                            pending.push(Work::Pointer(pointer))
                        }
                        Some(RootCallArgument::Array(tag, pointer)) => {
                            pending.push(Work::Wrap(tag));
                            pending.push(Work::Pointer(pointer));
                        }
                        None => {
                            // TODO(M5): give the remaining argument kinds root
                            // routes; this exports the argument alone, under a
                            // census kind naming the root's kind.
                            let argument = {
                                let _conversion =
                                    crate::omt_census::enter(unrouted_argument_kind(root));
                                crate::kernel::KernelTermExport::default()
                                    .argument(root)
                                    .expect("root call argument")
                            };
                            match argument {
                                crate::kernel::program_argument!(value) => {
                                    values.push(self.intern_expression(Work::Value(&value)))
                                }
                                A::SharedMachine(crate::kernel::MachineCallArgument(value)) => {
                                    pending.push(Work::Wrap(ArgumentTag::Value(
                                        value.ty().program_type(),
                                    )));
                                    values.push(self.intern_shared_machine(
                                        value.arithmetic_root(),
                                        W::of_machine_type(value.ty()),
                                    ));
                                }
                                A::Algebraic(term) => {
                                    if tagged {
                                        pending.push(Work::Wrap(ArgumentTag::Algebraic));
                                    }
                                    values.push(self.intern_algebraic(&term));
                                }
                                A::Integer(term) => {
                                    pending.push(Work::Wrap(ArgumentTag::Integer));
                                    values.push(self.intern_shared_integer(&term));
                                }
                                A::ArrayRef {
                                    point,
                                    pointer,
                                    element_type,
                                } => {
                                    pending.push(Work::Wrap(ArgumentTag::Array(
                                        point.as_ref().map(ProgramPoint::congruence_read_key),
                                        element_type,
                                    )));
                                    values.push(self.intern_expression(Work::Value(&pointer)));
                                }
                            }
                        }
                    }
                    continue;
                }
                Work::AlgebraicRoot(root) => {
                    use crate::kernel::KernelTermNode as K;
                    let key =
                        crate::kernel::execution_value::storage_keys::algebraic_for_root(root);
                    if let Some(class) = self.algebraic_root_class(&key) {
                        values.push(class);
                        continue;
                    }
                    match root.node() {
                        K::Variable(variable) => {
                            let crate::kernel::KernelType::Algebraic(ty) = root.ty() else {
                                unreachable!("algebraic root")
                            };
                            let ty = ty.clone();
                            let class = self.intern_node(Node::AlgebraicVariable(ty, *variable));
                            self.remember_algebraic_root(key, class);
                            values.push(class);
                        }
                        K::Constructor(constructor) => {
                            let ty = constructor.algebraic_type.clone();
                            let arity = constructor.fields.len();
                            let head = self.intern_node(Node::AlgebraicConstructor(
                                ty,
                                constructor.variant.clone(),
                                arity,
                            ));
                            pending.push(Work::RememberAlgebraicRoot(key));
                            pending.push(Work::Call(head, arity));
                            pending.extend(
                                constructor.fields.iter().rev().map(|field| {
                                    Work::RootArgument(field, RootArgumentMode::Field)
                                }),
                            );
                        }
                        K::If {
                            arguments: [guard, yes, no],
                        } => {
                            let crate::kernel::KernelType::Algebraic(ty) = root.ty() else {
                                unreachable!("algebraic root")
                            };
                            let head = self.choice_head(ResultSort::Algebraic(ty.clone()), guard);
                            pending.push(Work::RememberAlgebraicRoot(key));
                            pending.push(Work::Call(head, 2));
                            pending.push(Work::AlgebraicRoot(no));
                            pending.push(Work::AlgebraicRoot(yes));
                        }
                        K::Match(_) => {
                            let crate::kernel::KernelType::Algebraic(ty) = root.ty() else {
                                unreachable!("algebraic root")
                            };
                            let node = self.algebraic_atom(
                                ty.clone(),
                                A::Algebraic(crate::kernel::AlgebraicArgument::from_root(
                                    root.clone(),
                                )),
                            );
                            self.queue_constructor_match(
                                node,
                                root.clone(),
                                super::MatchCarrier::Algebraic,
                            );
                            self.remember_algebraic_root(key, node);
                            values.push(node);
                        }
                        K::AlgebraicCall(call) => {
                            pending.push(Work::RememberAlgebraicRoot(key));
                            pending.push(Work::Application(
                                CallInput::Retained(
                                    &call.name,
                                    &call.arguments,
                                    &call.shared_machine_arguments,
                                ),
                                ResultSort::Algebraic(call.algebraic_type.clone()),
                            ));
                        }
                        // TODO(M5): a numeric address class read from the
                        // shared address; this exports the address alone.
                        K::AlgebraicRead(read) => {
                            let crate::kernel::KernelType::Algebraic(ty) = root.ty() else {
                                unreachable!("algebraic read")
                            };
                            let ty = ty.clone();
                            let (point, address) = read.parts();
                            let head = self.intern_node(Node::AlgebraicMemoryRead(
                                ty,
                                point.congruence_read_key(),
                            ));
                            let address = self.numeric_address(
                                &address.export().expect("algebraic read address"),
                            );
                            let node = self.intern_node(Node::Apply(head, address));
                            self.remember_algebraic_root(key, node);
                            values.push(node);
                        }
                        _ => unreachable!("algebraic root kind"),
                    }
                    continue;
                }
                Work::RememberAlgebraicRoot(key) => {
                    let class = *values.last().expect("algebraic root class");
                    self.remember_algebraic_root(key, class);
                    continue;
                }
                Work::Pointer(pointer) => {
                    values.push(self.intern_pointer_argument(pointer));
                    continue;
                }
                Work::Value(value) => {
                    let value = value.numeric_value();
                    if let Some(FloatOperandView::Shared(root)) =
                        FloatOperandView::from_value(value)
                    {
                        pending.push(Work::Wrap(ArgumentTag::Value(value.program_type())));
                        pending.push(Work::Float(root));
                        continue;
                    }
                    if let ProgramValue::Int64(word) = value {
                        pending.push(Work::Wrap(ArgumentTag::Value(ProgramType::Int64)));
                        pending.push(Work::CommonMachine(word.operand_root(), W::Bits64));
                        continue;
                    }
                    if let ProgramValue::UInt64(word) = value {
                        pending.push(Work::Wrap(ArgumentTag::Value(ProgramType::UInt64)));
                        pending.push(Work::CommonMachine(word.operand_root(), W::Bits64));
                        continue;
                    }
                    if let Some((format, crate::kernel::MachineOperandView::Shared(root))) = value
                        .written_integer_operand()
                        .filter(|(format, _)| matches!(format.bits(), 8 | 16 | 32 | 128))
                    {
                        let width = match format.bits() {
                            8 => W::Bits8,
                            16 => W::Bits16,
                            32 => W::Bits32,
                            _ => W::Bits128,
                        };
                        pending.push(Work::Wrap(ArgumentTag::Value(format.program_type())));
                        pending.push(Work::CommonMachine(root, width));
                        continue;
                    }
                    // A Bool travels as its byte carrier but keeps its own argument tag (C1).
                    if let ProgramValue::Bool(term) = value {
                        pending.push(Work::Wrap(ArgumentTag::Value(ProgramType::Bool)));
                        pending.push(Work::CommonMachine(term.operand_root(), W::Bits8));
                        continue;
                    }
                    if let ProgramValue::Pointer(pointer) = value {
                        values.push(self.intern_pointer_argument(pointer));
                        continue;
                    } else {
                        values.push(self.intern_node(Node::OpaqueArgument(
                            value.program_type(),
                            SharedPureApplication::intern(
                                String::new(),
                                vec![A::from(value.clone())],
                            ),
                        )));
                        continue;
                    }
                }
                Work::Wrap(tag) => {
                    let value = values.pop().expect("argument value");
                    let tag = self.intern_node(Node::ArgumentTag(tag));
                    Node::Apply(tag, value)
                }
                Work::Call(mut head, count) => {
                    let constructor = self.constructor_heads.contains_key(&head);
                    for argument in values.split_off(values.len() - count) {
                        head = self.intern_node(Node::Apply(head, argument));
                    }
                    if constructor {
                        self.retain_constructor_application(head);
                    }
                    values.push(head);
                    continue;
                }
            };
            let id = self.intern_node(node);
            values.push(id);
        }
        values.pop().expect("machine term")
    }

    /// The class of `Cast(source -> destination, v)` into an 8- or 16-bit
    /// format, given the class `value` of its operand `v`: the cast node,
    /// as every other conversion is interned (`Int32Unary::Cast` over a
    /// source of at most 32 bits, the applied `MachineUnary` over a 64-bit
    /// one), joined with the class of its word under rule K7
    /// (`representation::narrow_cast_word`): `w & m`, or `((w & m) ^ s) - s`
    /// for a signed destination, with `w` the operand's word or low word.
    ///
    /// The word is built from the operand's class, not from its term, so
    /// this adds at most five nodes and one merge whatever the operand's
    /// size, and a nested narrow cast is interned once. Its nodes are the
    /// ones the constructors' spelling of the word interns
    /// (`BitwiseAnd`, `BitwiseXor`, `Subtract`), so the
    /// written `x & 255u32` meets the cast's class.
    pub(super) fn narrow_cast_node(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        inverse: bool,
    ) -> u64 {
        let (node, unions) = self.narrow_cast_with_word(source, destination, value, inverse);
        self.join(MergeRule::NarrowRepresentation, unions[0]);
        node
    }

    /// [`Self::narrow_cast_node`] with its rule-K7 union queued on `pending`
    /// instead of closed, for a caller that is closing already.
    pub(super) fn narrow_cast_parts(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        pending: &mut PendingUnions,
    ) -> u64 {
        let (node, unions) = self.narrow_cast_with_word(source, destination, value, false);
        for union in unions {
            pending.push(MergeRule::NarrowRepresentation, union);
        }
        node
    }

    fn narrow_cast_constant(&mut self, bits: u32) -> u64 {
        if let Some(&id) = self.narrow_cast_constants.get(&bits) {
            return id;
        }
        let literal = crate::kernel::KernelTerm::int32_literal(bits);
        let id = self.intern_shared_machine(&literal, W::Bits32);
        self.narrow_cast_constants.insert(bits, id);
        id
    }

    /// The narrow cast node, and the union of its 32-bit widening at its
    /// word's format with its rule-K7' word, not yet joined. The cast is a
    /// value of its own width, so the word joins its widening, never the
    /// node itself.
    fn narrow_cast_with_word(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        inverse: bool,
    ) -> (u64, [(u64, u64); 1]) {
        crate::instrumentation::record_deterministic_work(1);
        let (mask, sign) = representation::narrow_carrier_mask(destination)
            .expect("a narrow destination has a carrier mask");
        let (node, word, word_format) = if source.bits() <= 32 {
            let node = self.intern_node(Node::Int32Unary(
                Int32Unary::Cast(source, destination),
                value,
            ));
            if inverse {
                self.register_byte_inverse(node, value);
            }
            // A narrow operand's word is its 32-bit widening: its `uint32`
            // widening where the graph has that one and not the `int32`
            // one, so a chain of `uint32` widenings adds no second widening
            // for the sibling relation to join through σ; its `int32`
            // widening otherwise.
            let (word, word_format) = if source.bits() < 32 {
                let widening = |to| Node::Int32Unary(Int32Unary::Cast(source, to), value);
                match (
                    self.nodes.get(&widening(MachineIntegerType::Int32)),
                    self.nodes
                        .get(&widening(MachineIntegerType::UInt32))
                        .copied(),
                ) {
                    (None, Some(unsigned)) => (unsigned, MachineIntegerType::UInt32),
                    _ => (
                        self.intern_node(widening(MachineIntegerType::Int32)),
                        MachineIntegerType::Int32,
                    ),
                }
            } else {
                (value, source)
            };
            (node, word, word_format)
        } else {
            let head = self.intern_node(Node::MachineUnary(
                U::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                },
                W::Bits32,
            ));
            let node = self.intern_node(Node::Apply(head, value));
            let low = self.intern_node(Node::MachineUnary(
                U::legacy_cast(MachineCastSpelling::UInt32From64),
                W::Bits32,
            ));
            (
                node,
                self.intern_node(Node::Apply(low, value)),
                MachineIntegerType::UInt32,
            )
        };
        let mask = self.narrow_cast_constant(mask);
        let mut carrier = self.intern_node(Node::Int32Binary(
            Int32Binary::Other(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::BitwiseAnd,
            ),
            word,
            mask,
        ));
        if let Some(sign) = sign {
            // `bitwise_xor` orders a constant before the masked word.
            let sign = self.narrow_cast_constant(sign);
            let flipped =
                self.intern_node(Node::Int32Binary(Int32Binary::BitwiseXor, sign, carrier));
            carrier = self.intern_node(Node::Int32Binary(
                Int32Binary::Other(
                    crate::kernel::MachineIntegerType::Int32,
                    crate::kernel::MachineBinaryOp::Subtract,
                ),
                flipped,
                sign,
            ));
        }
        // The word is a value of `word_format`: the operand's own 32-bit
        // format, a narrow operand's widening's, or `uint32` for a 64-bit
        // operand's low word. The cast's widening at that format is the
        // masked word. The other widening is interned only where a term
        // names it; it is then σ of this one (the sibling relation,
        // `machine_relations`), so its word is σ of the masked word.
        let widening = self.intern_node(Node::Int32Unary(
            Int32Unary::Cast(destination, word_format),
            node,
        ));
        (node, [(widening, carrier)])
    }

    pub(super) fn algebraic_nodes(
        &mut self,
        a: AlgebraicOperand<'_>,
        b: AlgebraicOperand<'_>,
    ) -> Option<(u64, u64)> {
        if a.algebraic_type() != b.algebraic_type() {
            return None;
        }
        let a = self.intern_algebraic_operand(a);
        let b = self.intern_algebraic_operand(b);
        self.register_pending_loads();
        Some((a, b))
    }

    pub(in crate::kernel::equality_graph) fn are_algebraic_equal(
        &mut self,
        a: AlgebraicOperand<'_>,
        b: AlgebraicOperand<'_>,
    ) -> bool {
        self.algebraic_nodes(a, b)
            .is_some_and(|(a, b)| self.root(a) == self.root(b))
    }

    pub(in crate::kernel::equality_graph) fn add_algebraic_equality(
        &mut self,
        a: AlgebraicOperand<'_>,
        b: AlgebraicOperand<'_>,
    ) -> bool {
        let Some((left, right)) = self.algebraic_nodes(a, b) else {
            return false;
        };
        let changed = self.join(MergeRule::AlgebraicEquality, (left, right));
        for (node, operand) in [(left, a), (right, b)] {
            match operand {
                AlgebraicOperand::Written(term) => {
                    if matches!(
                        term.node,
                        crate::kernel::AlgebraicTermNode::Constructor { .. }
                    ) {
                        self.retain_algebraic_constructor(node, term.clone().into());
                    }
                }
                AlgebraicOperand::Root(root) => {
                    if matches!(root.node(), crate::kernel::KernelTermNode::Constructor(_)) {
                        self.retain_algebraic_constructor(
                            node,
                            crate::kernel::StoredAlgebraicTerm::from_root(root.clone())
                                .expect("algebraic constructor root"),
                        );
                    }
                }
            }
        }
        self.fire_queued_constructor_matches();
        changed
    }

    pub(in crate::kernel::equality_graph) fn known_algebraic_constructor(
        &mut self,
        model: &crate::kernel::AlgebraicTerm,
    ) -> Option<crate::kernel::AlgebraicTerm> {
        let node = self.intern_algebraic(model);
        self.register_pending_loads();
        // TODO(M5) consumer still written: callers read the written constructor.
        self.algebraic_constructors
            .get(&self.root(node))
            .map(|constructor| constructor.old_form().clone())
    }

    pub(in crate::kernel::equality_graph) fn add_pointer_equality(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
    ) -> bool {
        let roots = (
            self.provenance_node(a.provenance()),
            self.provenance_node(b.provenance()),
        );
        let bounds = (self.bounds_node(a), self.bounds_node(b));
        let counts = self.count_nodes(a, b);
        let a = self.intern_pointer_argument(a);
        let b = self.intern_pointer_argument(b);
        self.register_pending_loads();
        let mut pending = PendingUnions::default();
        pending.push(MergeRule::PointerProjection, roots);
        pending.push(MergeRule::PointerProjection, bounds);
        if let Some(counts) = counts {
            pending.push(MergeRule::PointerProjection, counts);
        }
        pending.push(MergeRule::PointerEquality, (a, b));
        self.close_pending(pending)
    }

    /// The element-count pair of two equal wide pointers. A thin pair has
    /// none; a thin and a wide pointer are never equal values.
    fn count_nodes(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
    ) -> Option<(u64, u64)> {
        let counts = [
            a.shared()
                .element_count_root()
                .map(crate::kernel::MachineOperandView::Shared)?,
            b.shared()
                .element_count_root()
                .map(crate::kernel::MachineOperandView::Shared)?,
        ];
        let [left, right] = self.machine_classes(W::Bits64, counts);
        Some((left, right))
    }

    pub(in crate::kernel::equality_graph) fn merge_pointer_read_domains(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        if self.read_domains.equal(a, b) {
            return false;
        }
        let left = self.read_domains.representative(a);
        let right = self.read_domains.representative(b);
        self.read_domains.insert(a, b, |a, _| a.clone());
        let joined = self.read_domains.representative(a);
        // A source registration need not manufacture congruence applications.
        // Merge just the domain nodes that selected consumers already named;
        // later consumers select the retained domain representative directly.
        let mut pending = PendingUnions::default();
        for nodes in [
            &mut self.read_provenance_nodes,
            &mut self.bounds_origin_nodes,
        ] {
            let a = nodes.get(&left).copied();
            let b = nodes.get(&right).copied();
            nodes.remove(&left);
            nodes.remove(&right);
            if let Some(node) = a.or(b) {
                nodes.insert(joined.clone(), node);
            }
            if let (Some(a), Some(b)) = (a, b) {
                pending.push(MergeRule::ReadDomain, (a, b));
            }
        }
        self.close_pending(pending);
        true
    }

    pub(in crate::kernel::equality_graph) fn merge_provenance(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        let a = self.provenance_node(a);
        let b = self.provenance_node(b);
        self.join(MergeRule::Provenance, (a, b))
    }

    pub(in crate::kernel::equality_graph) fn provenance_equal(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        let a = self.provenance_node(a);
        let b = self.provenance_node(b);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    pub(in crate::kernel::equality_graph) fn pointer_values_equal(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
    ) -> bool {
        let a = self.intern_pointer_argument(a);
        let b = self.intern_pointer_argument(b);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    /// Join the components of two complete pointer values already known
    /// equal: their provenance and bounds here, and their addresses in the
    /// block layer, as `EqualityGraph::add_pointer_equality` does for a
    /// stated equality.
    pub(super) fn join_pointer_components(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
        pending: &mut PendingUnions,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        let roots = (
            self.provenance_node(a.provenance()),
            self.provenance_node(b.provenance()),
        );
        let bounds = (self.bounds_node(a), self.bounds_node(b));
        pending.push(MergeRule::PointerProjection, roots);
        pending.push(MergeRule::PointerProjection, bounds);
        if let Some(counts) = self.count_nodes(a, b) {
            pending.push(MergeRule::PointerProjection, counts);
        }
        self.pointer_address_merges
            .push_back((a.address().clone(), b.address().clone()));
    }

    pub(super) fn retain_pointer_value(&mut self, node: u64, value: crate::kernel::Pointer) {
        let root = self.root(node);
        Self::retain_pointer(&mut self.pointer_values, root, Cow::Owned(value));
    }

    pub(super) fn retain_pointer(
        values: &mut PersistentMap<u64, crate::kernel::Pointer>,
        root: u64,
        value: Cow<'_, crate::kernel::Pointer>,
    ) {
        let witness = match values.get(&root) {
            Some(previous) => crate::kernel::pointer_provenance::prefer_pointer(previous, &value),
            None => value.into_owned(),
        };
        values.insert(root, witness);
    }

    pub(in crate::kernel::equality_graph) fn pointer_value_representative(
        &mut self,
        value: &crate::kernel::Pointer,
    ) -> crate::kernel::Pointer {
        let node = self.intern_pointer_argument(value);
        self.register_pending_loads();
        // Return an actual retained value from the class. Bounds learned
        // through a separate bounds class are checker knowledge, exposed by
        // opaque_pointer_domain, never metadata synthesized onto this value.
        self.pointer_values
            .get(&self.root(node))
            .unwrap_or(value)
            .clone()
    }

    fn bounds_node(&mut self, value: &crate::kernel::Pointer) -> u64 {
        let node = if let Some(bounds) = value.bounds() {
            let head = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerSubobjectBounds));
            let width =
                self.intern_shared_machine(bounds.width(), crate::kernel::CarrierWidth::Bits32);
            let head = self.intern_node(Node::Apply(head, width));
            let start = self
                .address(bounds.start().base.clone(), bounds.start().offset.clone())
                .0;
            self.intern_node(Node::Apply(head, start))
        } else if value.bounds_are_known() {
            self.intern_node(Node::ArgumentTag(ArgumentTag::PointerRootBounds))
        } else {
            self.bounds_owner_node(value.bounds_owner().unwrap_or(value.provenance()))
        };
        let root = self.root(node);
        Self::retain_pointer(&mut self.bounds_values, root, Cow::Borrowed(value));
        node
    }

    fn bounds_owner_node(&mut self, origin: &crate::kernel::Address) -> u64 {
        let node = self.bounds_owner_node_without_calls(origin);
        self.retain_pointer_call_component(origin, node, ArgumentTag::PointerCallBounds);
        node
    }

    fn bounds_owner_node_without_calls(&mut self, origin: &crate::kernel::Address) -> u64 {
        let origin = self.read_domains.representative(origin);
        if let Some(node) = self.bounds_origin_nodes.get(&origin) {
            return *node;
        }
        if let Some(read) = origin.as_loaded_value() {
            let key = pointer_domain_read_key(&read);
            let cell = self
                .address(
                    read.defining_address.base.clone(),
                    read.defining_address.offset.clone(),
                )
                .0;
            let head = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerBoundsRead(key)));
            let node = self.intern_node(Node::Apply(head, cell));
            self.bounds_origin_nodes.insert(origin, node);
            return node;
        }
        let node = self.intern_node(Node::BoundsOrigin(Arc::new(AddressKey::native(&origin))));
        self.bounds_origin_nodes.insert(origin, node);
        node
    }

    /// Read an admitted domain witness. All node creation, read registration
    /// and witness maintenance belongs to producers, never this query.
    pub(in crate::kernel::equality_graph) fn opaque_pointer_domain(
        &self,
        origin: &crate::kernel::Address,
    ) -> crate::kernel::assumptions::PointerDomain {
        use crate::kernel::assumptions::PointerDomain;
        crate::instrumentation::record_deterministic_work(1);
        let origin = self.read_domains.representative(origin);
        let Some(node) = self.bounds_origin_nodes.get(&origin) else {
            return PointerDomain::Unknown;
        };
        let Some(witness) = self.bounds_values.get(&self.root(*node)) else {
            return PointerDomain::Unknown;
        };
        PointerDomain::intrinsic(witness)
    }

    /// Only a complete pointer-value equality can connect an opaque bounds
    /// to the root-bounds tag. Numeric address equality cannot do so.
    #[cfg(test)]
    pub(in crate::kernel::equality_graph) fn bounds_owner_is_root(
        &mut self,
        origin: &crate::kernel::Address,
    ) -> bool {
        let bounds = self.bounds_owner_node(origin);
        let root = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerRootBounds));
        self.register_pending_loads();
        self.root(bounds) == self.root(root)
    }

    pub(in crate::kernel::equality_graph) fn bounds_owners_equal(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        let a = self.bounds_owner_node(a);
        let b = self.bounds_owner_node(b);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    fn provenance_node(&mut self, origin: &crate::kernel::Address) -> u64 {
        let node = self.provenance_node_without_calls(origin);
        self.retain_pointer_call_component(origin, node, ArgumentTag::PointerCallProvenance);
        node
    }

    /// Complete result domains depend on complete arguments. Their parallel
    /// function head never joins raw output-address equations. Queue the one
    /// selected identity definition so nested calls stay iterative.
    fn retain_pointer_call_component(
        &mut self,
        origin: &crate::kernel::Address,
        component: u64,
        tag: ArgumentTag,
    ) {
        let AddressBase::PureFunctionApplication(application) = &origin.base else {
            return;
        };
        // This internal constructor names numeric coordinates only. Equal
        // words cannot identify the provenance or bounds of their casts.
        if application.integer_address_root().is_some() {
            return;
        }
        if !matches!(origin.offset.view(), OffsetView::Constant(0)) {
            return;
        }
        let identity = self.pointer_call_identity(application);
        let head = self.intern_node(Node::ArgumentTag(tag));
        let projected = self.intern_node(Node::Apply(head, identity));
        self.join(MergeRule::PointerCallDefinition, (component, projected));
    }

    /// The identity node of a pointer- or slice-valued application, keyed by
    /// the application. Its first interning queues its definition from the
    /// argument classes, so applications to equal arguments share it.
    fn pointer_call_identity(&mut self, application: &SharedPureApplication) -> u64 {
        let key = Node::PointerFunctionIdentity(application.clone());
        let new = !self.nodes.contains_key(&key);
        let identity = self.intern_node(key);
        if new {
            self.pending_pointer_identities
                .push((identity, application.clone()));
        }
        identity
    }

    /// The class of `f(x).len()`, the element count of the slice a
    /// slice-valued pure application returns (`design/rust-slice-values.md`,
    /// step 2b-iii-b-ii): a projection of the application's identity beside
    /// its provenance and bounds. One key lookup; the identity's definition
    /// from the argument classes is queued once.
    pub(super) fn pure_application_count(&mut self, application: &SharedPureApplication) -> u64 {
        let identity = self.pointer_call_identity(application);
        let head = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerCallCount));
        self.intern_node(Node::Apply(head, identity))
    }

    fn provenance_node_without_calls(&mut self, origin: &crate::kernel::Address) -> u64 {
        // Congruence here uses the cell a complete pointer was read from.
        // Equality of the loaded pointer's numeric address never merges this
        // node with a different value origin.
        let origin = self.read_domains.representative(origin);
        if let Some(node) = self.read_provenance_nodes.get(&origin) {
            return *node;
        }
        if let Some(read) = origin.as_loaded_value() {
            let key = pointer_domain_read_key(&read);
            let cell = self
                .address(
                    read.defining_address.base.clone(),
                    read.defining_address.offset.clone(),
                )
                .0;
            let head = self.intern_node(Node::ArgumentTag(ArgumentTag::ProvenanceRead(key)));
            let node = self.intern_node(Node::Apply(head, cell));
            self.read_provenance_nodes.insert(origin, node);
            return node;
        }
        self.intern_node(Node::ProvenanceOrigin(Arc::new(AddressKey::native(
            &origin,
        ))))
    }

    fn algebraic_atom(&mut self, ty: crate::kernel::AlgebraicType, argument: A) -> u64 {
        self.intern_node(Node::AlgebraicAtom(
            ty,
            SharedPureApplication::intern(String::new(), vec![argument]),
        ))
    }

    fn machine_comparison_kind(
        format: MachineIntegerType,
        relation: CompareRelation,
    ) -> Option<ConditionKind> {
        use CompareRelation::*;
        use ConditionKind::*;
        use MachineIntegerType::*;
        Some(match (format, relation) {
            (Int8 | UInt8 | Int16 | UInt16 | Int32 | UInt32, Equal) => Int32Eq,
            (Int32, LessThan) => Int32Lt,
            (Int32, LessEqual) => Int32Le,
            (Int32, GreaterThan) => Int32Gt,
            (Int32, GreaterEqual) => Int32Ge,
            (UInt32, LessThan) => UInt32Lt,
            (UInt32, LessEqual) => UInt32Le,
            (UInt32, GreaterThan) => UInt32Gt,
            (UInt32, GreaterEqual) => UInt32Ge,
            (Int64, Equal) => UInt64Eq,
            (Int64, LessThan) => Int64Lt,
            (Int64, LessEqual) => Int64Le,
            (Int64, GreaterThan) => Int64Gt,
            (Int64, GreaterEqual) => Int64Ge,
            (UInt64, LessThan) => UInt64Lt,
            (UInt64, LessEqual) => UInt64Le,
            (UInt64, GreaterThan) => UInt64Gt,
            (UInt64, GreaterEqual) => UInt64Ge,
            _ => return None,
        })
    }

    fn machine_comparison_width(
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> W {
        if relation == CompareRelation::Equal && format.bits() == 32 {
            match left.root_width().or_else(|| right.root_width()) {
                Some(width @ (W::Bits8 | W::Bits16)) => width,
                _ => W::Bits32,
            }
        } else {
            W::of_machine_type(format)
        }
    }

    pub(in crate::kernel::equality_graph) fn machine_comparison_node(
        &mut self,
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> Option<u64> {
        let kind = Self::machine_comparison_kind(format, relation)?;
        // Equality of a native narrow value uses its own carrier even when
        // written with the 32-bit equality constructor.
        let width = Self::machine_comparison_width(format, relation, [left, right]);
        let [left, right] =
            [left, right].map(|operand| self.intern_machine_operand(operand, width));
        Some(self.intern_node(Node::Condition(kind, left, right)))
    }

    fn integer_comparison_kind(operator: IntegerComparisonOperator) -> ConditionKind {
        use IntegerComparisonOperator as Op;
        match operator {
            Op::Equal => ConditionKind::IntegerEq,
            Op::NotEqual => ConditionKind::IntegerNe,
            Op::LessThan => ConditionKind::IntegerLt,
            Op::LessEqual => ConditionKind::IntegerLe,
            Op::GreaterThan => ConditionKind::IntegerGt,
            Op::GreaterEqual => ConditionKind::IntegerGe,
        }
    }

    fn integer_comparison_node(
        &mut self,
        operator: IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
    ) -> u64 {
        let [left, right] = operands.map(|term| self.intern_shared_integer(term));
        self.intern_node(Node::Condition(
            Self::integer_comparison_kind(operator),
            left,
            right,
        ))
    }

    pub(in crate::kernel::equality_graph) fn admit_integer_comparison(
        &mut self,
        op: IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
        value: bool,
    ) {
        let node = self.integer_comparison_node(op, operands);
        self.admit_bool_node(node, Some(Self::integer_comparison_kind(op)), value);
    }

    pub(in crate::kernel::equality_graph) fn may_know_integer_comparison(
        &self,
        op: IntegerComparisonOperator,
        value: bool,
    ) -> bool {
        self.may_know_kind(Self::integer_comparison_kind(op), value)
    }

    pub(in crate::kernel::equality_graph) fn knows_integer_comparison(
        &mut self,
        op: IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
        value: bool,
    ) -> bool {
        let node = self.integer_comparison_node(op, operands);
        self.knows_condition_node(node, value, None)
    }

    pub(in crate::kernel::equality_graph) fn written_equality_node(
        &mut self,
        condition: &C,
    ) -> Option<u64> {
        if let Some(node) =
            condition.with_written_pointer_equality(|pair| self.pointer_equation_node(pair))
        {
            return Some(node);
        }
        self.algebraic_condition_node(
            condition
                .operand_view()
                .algebraic_equality_operands()?
                .map(AlgebraicOperand::Root),
        )
    }

    fn algebraic_condition_node(&mut self, [a, b]: [AlgebraicOperand<'_>; 2]) -> Option<u64> {
        let (left, right) = self.algebraic_nodes(a, b)?;
        Some(self.intern_node(Node::Condition(ConditionKind::AlgebraicEq, left, right)))
    }

    pub(in crate::kernel::equality_graph) fn may_know_algebraic_disequality(&self) -> bool {
        self.may_know_kind(ConditionKind::AlgebraicEq, false)
    }

    pub(in crate::kernel::equality_graph) fn knows_algebraic_disequality(
        &mut self,
        operands: [AlgebraicOperand<'_>; 2],
    ) -> bool {
        self.algebraic_condition_node(operands)
            .is_some_and(|node| self.knows_condition_node(node, false, None))
    }

    pub(in crate::kernel::equality_graph) fn admit_algebraic_disequality(
        &mut self,
        operands: [AlgebraicOperand<'_>; 2],
    ) -> bool {
        let Some(node) = self.algebraic_condition_node(operands) else {
            return false;
        };
        self.condition_kinds = self
            .condition_kinds
            .with_value((ConditionKind::AlgebraicEq, false));
        self.register_pending_loads();
        self.retain_condition_truth(node, 2);
        true
    }

    fn machine_predicate_node(
        &mut self,
        operator: crate::kernel::BitvectorComparisonOp,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> Option<u64> {
        use crate::kernel::BitvectorComparisonOp;
        match operator {
            BitvectorComparisonOp::Compare(format, relation) => {
                self.machine_comparison_node(format, relation, operands)
            }
            BitvectorComparisonOp::Overflows(MachineIntegerType::Int32, OverflowOperation::Add) => {
                Some(self.int32_add_overflow_node(operands))
            }
            _ => None,
        }
    }
    fn pointer_equation_node(&mut self, pair: WrittenPointerEquality<'_>) -> u64 {
        use ConditionKind::*;
        let (kind, left, right) = match pair {
            WrittenPointerEquality::Pointer([a, b]) => (
                PointerEq,
                self.intern_pointer_argument(a),
                self.intern_pointer_argument(b),
            ),
            WrittenPointerEquality::Address([a, b]) => (
                AddressEq,
                self.address(a.base.clone(), a.offset.clone()).0,
                self.address(b.base.clone(), b.offset.clone()).0,
            ),
            WrittenPointerEquality::Offset([a, b]) => (OffsetEq, self.intern(a), self.intern(b)),
        };
        let node = self.intern_node(Node::Condition(kind, left, right));
        if let WrittenPointerEquality::Address([a, b]) = pair
            && a.base == b.base
        {
            // These are two views of the same predicate, not a new premise.
            // Retaining both avoids reconstructing a cancelled base from an
            // arbitrary representative after later pointer aliases merge.
            let a = self.intern(&a.offset);
            let b = self.intern(&b.offset);
            let offsets = self.intern_node(Node::Condition(OffsetEq, a, b));
            self.join(MergeRule::SameBasePredicate, (node, offsets));
        }
        node
    }

    fn written_equality_kind(condition: &C) -> Option<ConditionKind> {
        Some(match condition.pointer_equality()? {
            crate::kernel::PointerEquality::Address(_) => ConditionKind::AddressEq,
            crate::kernel::PointerEquality::Pointer(_) => ConditionKind::PointerEq,
            crate::kernel::PointerEquality::Offset(_) => ConditionKind::OffsetEq,
        })
    }

    pub(super) fn intern_bool_cast(
        &mut self,
        destination: MachineIntegerType,
        guard: &C,
        width: W,
    ) -> Option<u64> {
        if width != W::of_machine_type(destination) {
            return None;
        }
        let condition = self.stored_bool_node(guard)?;
        let head = self.intern_node(Node::BoolCast(destination));
        let cast = self.intern_node(Node::Apply(head, condition));
        if width != W::Bits128 {
            let mut constant = |bits| {
                let word = crate::kernel::KernelTerm::written_machine_literal(destination, bits);
                self.intern_shared_machine(&word, width)
            };
            let zero = constant(0);
            let one = constant(1);
            self.link_bool_cast(cast, condition, zero, one);
        }
        Some(cast)
    }

    fn stored_bool_node(&mut self, value: &C) -> Option<u64> {
        if let Some(application) = value
            .root()
            .and_then(|root| root.boolean_call_application())
        {
            return Some(self.intern_bool_call(&application));
        }
        self.bool_operand_node(value.producer_view())
    }

    fn bool_operand_node(&mut self, operand: crate::kernel::BooleanOperandView<'_>) -> Option<u64> {
        use crate::kernel::BooleanOperandView;
        if let BooleanOperandView::Shared(root) = operand
            && (operand.conditional().is_some() || operand.equality().is_some())
        {
            let graph = std::cell::RefCell::new(self);
            return root
                .map_boolean_with_connectives_cached(
                    |term| {
                        graph
                            .borrow()
                            .shared_boolean_classes
                            .get(&term.id())
                            .map(|(_, node)| *node)
                    },
                    |leaf| {
                        graph
                            .borrow_mut()
                            .bool_atom_node(BooleanOperandView::Shared(leaf))
                            .ok_or(())
                    },
                    |term, children| {
                        let mut graph = graph.borrow_mut();
                        let node = match children {
                            [guard, yes, no] => {
                                let mut node = graph.intern_node(Node::Choice(ResultSort::Bool));
                                for &child in [guard, yes, no] {
                                    node = graph.intern_node(Node::Apply(node, child));
                                }
                                node
                            }
                            &[left, right] => graph.intern_node(Node::Condition(
                                ConditionKind::BoolEq,
                                left,
                                right,
                            )),
                            _ => unreachable!("Boolean connective arity"),
                        };
                        graph
                            .shared_boolean_classes
                            .insert(term.id(), (term.clone(), node));
                        Ok(node)
                    },
                )
                .ok();
        }
        self.bool_atom_node(operand)
    }

    fn bool_atom_node(&mut self, operand: crate::kernel::BooleanOperandView<'_>) -> Option<u64> {
        if let Some(value) = operand.constant() {
            let node = self.intern_node(Node::BoolConstant(value));
            self.retain_condition_truth(node, if value { 1 } else { 2 });
            return Some(node);
        }
        if let Some(variable) = operand.variable() {
            let fresh = !self.nodes.contains_key(&Node::BoolVariable(*variable));
            let node = self.intern_node(Node::BoolVariable(*variable));
            if fresh && let Some(truth) = self.bool_binder_truth.get(variable).copied() {
                self.retain_condition_truth(node, truth);
            }
            return Some(node);
        }
        // A call without a written application is read from its root, each
        // argument routed by its kind.
        if let crate::kernel::BooleanOperandView::Shared(root) = operand
            && root.ty() == &crate::kernel::KernelType::Bool
            && let crate::kernel::KernelTermNode::Call { name, arguments } = root.node()
            && root.written_boolean_application().is_none()
        {
            return Some(self.intern_root_bool_call(name, arguments));
        }
        if let Some(call) = operand.written_call() {
            return Some(self.intern_bool_call(&call));
        }
        if let crate::kernel::BooleanOperandView::Shared(root) = operand
            && let Some((op, operands)) = integer_comparison_field(root)
        {
            return Some(self.integer_comparison_node(op, operands.each_ref()));
        }
        if let Some((operator, operands)) = operand.machine_predicate() {
            return super::super::with_graph_machine_operands(operands, |operands| {
                self.machine_predicate_node(operator, operands)
            });
        }
        if let Some(operands) = operand.algebraic_equality_operands() {
            return self.algebraic_condition_node(operands.map(AlgebraicOperand::Root));
        }
        if operand.float_predicate().is_some() {
            return Some(self.float_predicate_node(operand.root()));
        }
        Some(
            operand
                .pointer_equality()?
                .with_written(|pair| self.pointer_equation_node(pair)),
        )
    }

    /// Admit a fact about a `Bool` value: its class's truth, and for a true
    /// equality the merge of its operands' classes (rule L-Eq). A binder's
    /// fact is admitted only once some `Bool` value has interned the binder,
    /// so a fact no `Bool` value names adds nothing. One node per subterm,
    /// one merge.
    pub(in crate::kernel::equality_graph) fn admit_bool_binder(
        &mut self,
        variable: crate::kernel::Variable,
        value: bool,
    ) {
        let truth = if value { 1 } else { 2 };
        let known = self.bool_binder_truth.get(&variable).copied().unwrap_or(0);
        if known | truth != known {
            self.bool_binder_truth.insert(variable, known | truth);
        }
        if let Some(node) = self.nodes.get(&Node::BoolVariable(variable)).copied() {
            self.admit_bool_node(node, None, value);
        }
    }

    pub(in crate::kernel::equality_graph) fn admit_bool_connective(
        &mut self,
        condition: crate::kernel::BooleanOperandView<'_>,
        value: bool,
    ) {
        let kind = if condition.equality().is_some() {
            ConditionKind::BoolEq
        } else {
            ConditionKind::BoolValue
        };
        if let Some(node) = self.bool_operand_node(condition) {
            self.admit_bool_node(node, Some(kind), value);
        }
    }

    pub(in crate::kernel::equality_graph) fn admit_bool_call(
        &mut self,
        application: &SharedPureApplication,
        value: bool,
    ) {
        let node = self.intern_bool_call(application);
        self.admit_bool_node(node, Some(ConditionKind::BoolValue), value);
    }

    fn admit_bool_node(&mut self, node: u64, kind: Option<ConditionKind>, value: bool) {
        if let Some(kind) = kind {
            self.condition_kinds = self.condition_kinds.with_value((kind, value));
        }
        self.register_pending_loads();
        if value
            && kind == Some(ConditionKind::BoolEq)
            && let Some(Application::Condition(_, left, right)) =
                self.applications.get(&node).copied()
        {
            self.join(MergeRule::BoolEquality, (left, right));
        }
        self.retain_condition_truth(node, if value { 1 } else { 2 });
    }

    /// Whether a `Bool` binder's class has the truth `value`, which an L-Eq
    /// merge can give it. A binder no `Bool` value has interned is not
    /// looked at further: its own facts are the fact context's.
    pub(in crate::kernel::equality_graph) fn knows_bool_binder(
        &self,
        variable: crate::kernel::Variable,
        value: bool,
    ) -> bool {
        let Some(node) = self.nodes.get(&Node::BoolVariable(variable)).copied() else {
            return false;
        };
        let truth = if value { 1 } else { 2 };
        self.condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
    }

    /// Whether the graph holds `ConditionIs(condition, value)` for a `Bool`
    /// value: its class's truth, or for a true equality its operands' meeting.
    pub(in crate::kernel::equality_graph) fn knows_bool_condition(
        &mut self,
        condition: crate::kernel::BooleanOperandView<'_>,
        value: bool,
    ) -> bool {
        let Some(node) = self.bool_operand_node(condition) else {
            return false;
        };
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        if self
            .condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
        {
            return true;
        }
        if value
            && let Some(Application::Condition(
                ConditionKind::BoolEq | ConditionKind::FloatIdentity(_),
                left,
                right,
            )) = self.applications.get(&node).copied()
        {
            return self.root(left) == self.root(right);
        }
        false
    }

    fn may_know_kind(&self, kind: ConditionKind, value: bool) -> bool {
        self.condition_kinds.contains(&(kind, value))
            || (kind == ConditionKind::OffsetEq
                && self
                    .condition_kinds
                    .contains(&(ConditionKind::AddressEq, value)))
            || (kind == ConditionKind::AddressEq
                && self
                    .condition_kinds
                    .contains(&(ConditionKind::OffsetEq, value)))
    }

    pub(in crate::kernel::equality_graph) fn may_know_machine_order(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        value: bool,
    ) -> bool {
        debug_assert_ne!(relation, CompareRelation::Equal);
        Self::machine_comparison_kind(format, relation)
            .is_some_and(|kind| self.may_know_kind(kind, value))
    }

    fn pointer_equation_kind(pair: WrittenPointerEquality<'_>) -> ConditionKind {
        match pair {
            WrittenPointerEquality::Address(_) => ConditionKind::AddressEq,
            WrittenPointerEquality::Pointer(_) => ConditionKind::PointerEq,
            WrittenPointerEquality::Offset(_) => ConditionKind::OffsetEq,
        }
    }

    pub(in crate::kernel::equality_graph) fn admit_pointer_disequality(
        &mut self,
        pair: WrittenPointerEquality<'_>,
    ) {
        let node = self.pointer_equation_node(pair);
        self.admit_bool_node(node, Some(Self::pointer_equation_kind(pair)), false);
    }

    pub(in crate::kernel::equality_graph) fn may_know_pointer_equation(
        &self,
        pair: WrittenPointerEquality<'_>,
        value: bool,
    ) -> bool {
        self.may_know_kind(Self::pointer_equation_kind(pair), value)
    }

    pub(in crate::kernel::equality_graph) fn may_know_written_equality(
        &self,
        condition: &C,
        value: bool,
    ) -> bool {
        Self::written_equality_kind(condition).is_some_and(|kind| self.may_know_kind(kind, value))
    }

    pub(in crate::kernel::equality_graph) fn may_know_machine_comparison(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        Self::machine_comparison_kind(format, relation).is_some_and(|kind| {
            self.may_know_kind(kind, value)
                // Separate narrow constant classes can refute an equation
                // without a disequality at this comparison's format.
                || (!value
                    && kind == ConditionKind::Int32Eq
                    && !self.narrow_constants.is_empty()
                    && matches!(
                        Self::machine_comparison_width(format, relation, operands),
                        W::Bits8 | W::Bits16
                    ))
        })
    }

    pub(in crate::kernel::equality_graph) fn admit_machine_comparison(
        &mut self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let Some(node) = self.machine_comparison_node(format, relation, operands) else {
            return false;
        };
        self.condition_kinds = self.condition_kinds.with_value((
            Self::machine_comparison_kind(format, relation).expect("supported comparison"),
            value,
        ));
        self.register_pending_loads();
        if format == MachineIntegerType::Int32 {
            use CompareRelation::*;
            let [a, b] = operands;
            let order = match (relation, value) {
                (LessThan, true) | (GreaterEqual, false) => Some((a, b, true)),
                (LessEqual, true) | (GreaterThan, false) => Some((a, b, false)),
                (GreaterThan, true) | (LessEqual, false) => Some((b, a, true)),
                (GreaterEqual, true) | (LessThan, false) => Some((b, a, false)),
                (Equal, _) => None,
            };
            if let Some((a, b, strict)) = order {
                if let Some(bound) = b.word32_constant() {
                    self.retain_signed_int32_interval(
                        a,
                        i64::from(i32::MIN),
                        i64::from(bound as i32) - i64::from(strict),
                    );
                }
                if let Some(bound) = a.word32_constant() {
                    self.retain_signed_int32_interval(
                        b,
                        i64::from(bound as i32) + i64::from(strict),
                        i64::from(i32::MAX),
                    );
                }
            }
        }
        self.retain_condition_truth(node, if value { 1 } else { 2 });
        if value
            && relation == CompareRelation::Equal
            && matches!(
                Self::machine_comparison_width(format, relation, operands),
                W::Bits8 | W::Bits16
            )
            && let Some(Application::Condition(ConditionKind::Int32Eq, left, right)) =
                self.applications.get(&node).copied()
        {
            self.join(MergeRule::MachineEquality, (left, right));
        }
        true
    }

    pub(in crate::kernel::equality_graph) fn admit_written_equality(
        &mut self,
        condition: &C,
        value: bool,
    ) -> bool {
        let Some(node) = self.written_equality_node(condition) else {
            return false;
        };
        self.condition_kinds = self.condition_kinds.with_value((
            Self::written_equality_kind(condition).expect("supported condition"),
            value,
        ));
        self.register_pending_loads();
        self.retain_condition_truth(node, if value { 1 } else { 2 });
        true
    }

    pub(in crate::kernel::equality_graph) fn may_know_observation_comparison(
        &self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView,
        value: bool,
    ) -> bool {
        use crate::kernel::machine_integer::Relation;
        let format = if view.format == MachineIntegerType::UInt64
            && matches!(view.relation, Relation::Equal | Relation::NotEqual)
        {
            MachineIntegerType::Int64
        } else {
            view.format
        };
        if matches!(
            (view.relation, value),
            (Relation::Equal, true) | (Relation::NotEqual, false)
        ) {
            return true;
        }
        let relations: &[CompareRelation] =
            if matches!(view.relation, Relation::Equal | Relation::NotEqual) {
                &[CompareRelation::Equal]
            } else {
                &[
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                ]
            };
        relations.iter().any(|relation| {
            Self::machine_comparison_kind(format, *relation).is_some_and(|kind| {
                self.condition_kinds.contains(&(kind, true))
                    || self.condition_kinds.contains(&(kind, false))
            })
        })
    }

    pub(in crate::kernel::equality_graph) fn knows_observation_comparison(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView,
        value: bool,
    ) -> bool {
        use crate::kernel::machine_integer::Relation;
        let (relation, truth) = match view.relation {
            Relation::Equal => (CompareRelation::Equal, value),
            Relation::NotEqual => (CompareRelation::Equal, !value),
            Relation::Less => (CompareRelation::LessThan, value),
            Relation::LessEqual => (CompareRelation::LessEqual, value),
        };
        let format =
            if relation == CompareRelation::Equal && view.format == MachineIntegerType::UInt64 {
                MachineIntegerType::Int64
            } else {
                view.format
            };
        let operands = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        if relation == CompareRelation::Equal && truth {
            let width = Self::machine_comparison_width(format, relation, operands);
            let [left, right] = self.machine_classes(width, operands);
            return self.root(left) == self.root(right);
        }
        use CompareRelation::*;
        let alternatives: &[(CompareRelation, bool, bool)] = match relation {
            LessThan => &[
                (LessThan, false, truth),
                (GreaterThan, true, truth),
                (GreaterEqual, false, !truth),
                (LessEqual, true, !truth),
            ],
            LessEqual => &[
                (LessEqual, false, truth),
                (GreaterEqual, true, truth),
                (GreaterThan, false, !truth),
                (LessThan, true, !truth),
            ],
            Equal => &[(Equal, false, truth)],
            _ => unreachable!("normalized comparison view"),
        };
        alternatives
            .iter()
            .copied()
            .any(|(relation, reverse, truth)| {
                let Some(kind) = Self::machine_comparison_kind(format, relation) else {
                    return false;
                };
                if !self.condition_kinds.contains(&(kind, truth)) {
                    return false;
                }
                let operands = if reverse {
                    [operands[1], operands[0]]
                } else {
                    operands
                };
                self.knows_machine_comparison(format, relation, operands, truth)
            })
    }

    pub(in crate::kernel::equality_graph) fn existing_nested_int32_order(
        &self,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> Option<bool> {
        if relation == CompareRelation::Equal {
            return None;
        }
        let kind = Self::machine_comparison_kind(MachineIntegerType::Int32, relation)?;
        self.existing_nested_int32_predicate(kind, operands, value)
    }

    pub(in crate::kernel::equality_graph) fn existing_nested_int32_overflow(
        &self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> Option<bool> {
        self.existing_nested_int32_predicate(ConditionKind::Int32AddOverflow, operands, value)
    }

    /// The exact producer index serves read-only probes across selected
    /// spellings. An alias learned inside a call can also prove a new
    /// application. In that case allow ordinary registration on a miss.
    /// Unknown operand shapes keep the ordinary registration path.
    fn existing_nested_int32_predicate(
        &self,
        kind: ConditionKind,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> Option<bool> {
        use crate::kernel::{MachineOperandView as V, SharedMachineIntegerTerm as M};

        if !self.condition_kinds.contains(&(kind, value)) {
            return Some(false);
        }
        let calls = operands.map(|operand| match operand {
            V::Shared(root) => M::existing_int32_nested_word_call(root),
        });
        if calls.iter().all(Option::is_none) {
            return None;
        }

        let existing_atom = |atom| self.nodes.get(&Node::Int32(MachineAtom(atom))).copied();
        let existing_class = |call: Option<Option<M>>, operand| -> Option<Option<u64>> {
            if let Some(call) = call {
                let found =
                    call.and_then(|call| self.nested_word_classes.get(&MachineAtom(call)).copied());
                if found.is_none() && self.has_equivalences() {
                    return None;
                }
                return Some(found);
            }
            let V::Shared(root) = operand;
            Some(M::existing_int32_literal(root)?.and_then(existing_atom))
        };
        let [left, right] = operands;
        let [left_call, right_call] = calls;
        let left = existing_class(left_call, left)?;
        let right = existing_class(right_call, right)?;
        let (Some(left), Some(right)) = (left, right) else {
            return Some(false);
        };
        let signature = Application::Condition(kind, left, right).signature(self);
        let truth = if value { 1 } else { 2 };
        Some(
            self.signatures
                .get(&signature)
                .and_then(|&node| self.condition_truth.get(&self.root(node)))
                .is_some_and(|known| known & truth != 0),
        )
    }

    pub(in crate::kernel::equality_graph) fn knows_machine_comparison(
        &mut self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let Some(node) = self.machine_comparison_node(format, relation, operands) else {
            return false;
        };
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        if self
            .condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
        {
            return true;
        }
        if relation == CompareRelation::Equal
            && matches!(
                Self::machine_comparison_width(format, relation, operands),
                W::Bits8 | W::Bits16
            )
            && let Some(Application::Condition(ConditionKind::Int32Eq, left, right)) =
                self.applications.get(&node).copied()
        {
            let (left, right) = (self.root(left), self.root(right));
            return if value {
                left == right
            } else {
                matches!((self.narrow_constants.get(&left), self.narrow_constants.get(&right)), (Some(a), Some(b)) if a != b)
            };
        }
        false
    }

    pub(in crate::kernel::equality_graph) fn may_know_int32_add_overflow(
        &self,
        value: bool,
    ) -> bool {
        self.condition_kinds
            .contains(&(ConditionKind::Int32AddOverflow, value))
    }

    fn int32_add_overflow_node(
        &mut self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> u64 {
        let [left, right] = operands.map(|operand| self.intern_machine_operand(operand, W::Bits32));
        self.intern_node(Node::Condition(
            ConditionKind::Int32AddOverflow,
            left,
            right,
        ))
    }

    pub(in crate::kernel::equality_graph) fn admit_int32_add_overflow(
        &mut self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) {
        let node = self.int32_add_overflow_node(operands);
        self.admit_bool_node(node, Some(ConditionKind::Int32AddOverflow), value);
    }

    pub(in crate::kernel::equality_graph) fn knows_int32_add_overflow_views(
        &mut self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let node = self.int32_add_overflow_node(operands);
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        self.condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
    }

    pub(in crate::kernel::equality_graph) fn knows_written_equality(
        &mut self,
        condition: &C,
        value: bool,
    ) -> bool {
        let Some(node) = self.written_equality_node(condition) else {
            return false;
        };
        let offsets = condition.operand_view().written_offset_operands();
        self.knows_condition_node(node, value, offsets)
    }
    pub(in crate::kernel::equality_graph) fn knows_pointer_equation(
        &mut self,
        pair: WrittenPointerEquality<'_>,
        value: bool,
    ) -> bool {
        let node = self.pointer_equation_node(pair);
        let offsets = match pair {
            WrittenPointerEquality::Offset(pair) => Some(pair),
            _ => None,
        };
        self.knows_condition_node(node, value, offsets)
    }
    fn knows_condition_node(
        &mut self,
        node: u64,
        value: bool,
        offsets: Option<[&AddressOffset; 2]>,
    ) -> bool {
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        if self
            .condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
        {
            return true;
        }
        let Some([a, b]) = offsets else {
            return false;
        };
        let left = self.intern(a);
        let right = self.intern(b);
        let (Some(left), Some(right)) = (
            self.addresses_by_offset.get(&self.root(left)).cloned(),
            self.addresses_by_offset.get(&self.root(right)).cloned(),
        ) else {
            return false;
        };
        // A common block makes this the same address predicate. Nominate only
        // addresses registered at these offsets, never scan ambient pointer facts
        // or infer offset disequality merely from distinct allocation identities.
        let (small, large) = if left.len() <= right.len() {
            (left, right)
        } else {
            (right, left)
        };
        for (block, a) in small.iter() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(b) = large.get(block) {
                for (a, b) in [(*a, *b), (*b, *a)] {
                    let address_condition =
                        self.intern_node(Node::Condition(ConditionKind::AddressEq, a, b));
                    if self
                        .condition_truth
                        .get(&self.root(address_condition))
                        .is_some_and(|known| known & truth != 0)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }
}

#[cfg(test)]
mod root_bool_call_tests {
    use super::*;
    use crate::kernel::test_terms::{folded_add, int32_literal, int32_value, int32_variable};
    use crate::kernel::{
        Address, BooleanOperandView, KernelTerm, KernelTermExport, KernelTermImport, KernelType,
        MachineOperandView::Shared, Pointer, ProgramType, Variable,
    };

    fn value_node(graph: &mut TermClasses, root: &KernelTerm) -> (u64, MergeRule) {
        match root.ty() {
            KernelType::Bool => (
                graph
                    .bool_operand_node(BooleanOperandView::Shared(root))
                    .unwrap(),
                MergeRule::BoolEquality,
            ),
            KernelType::Integer => (
                graph.intern_shared_integer(&SharedIntegerTerm::from_root(root.clone())),
                MergeRule::IntegerEquality,
            ),
            KernelType::Program(ty)
                if let Some(format) = MachineIntegerType::from_program_type(*ty) =>
            {
                (
                    graph.intern_shared_machine(root, W::native(format)),
                    MergeRule::MachineEquality,
                )
            }
            KernelType::Algebraic(_) => (
                graph.intern_algebraic_operand(AlgebraicOperand::Root(root)),
                MergeRule::AlgebraicEquality,
            ),
            KernelType::Program(ty) if KernelFloatType::from_program_type(*ty).is_some() => {
                (graph.intern_float(root), MergeRule::FloatIdentity)
            }
            other => panic!("missing test domain {other:?}"),
        }
    }

    /// Change just one input. Register before and after the premise in
    /// separate branches. Only an equation in this branch can identify the
    /// outputs. An equality of outputs alone cannot recover the premise.
    fn check_substitution([a, b]: [&KernelTerm; 2], [left, right]: [&KernelTerm; 2]) {
        let mut graph = TermClasses::default();
        let (x, rule) = value_node(&mut graph, a);
        let (y, other) = value_node(&mut graph, b);
        assert_eq!(rule, other);
        let mut early = graph.clone();
        early.join(rule, (x, y));
        let (l, _) = value_node(&mut early, left);
        let (r, _) = value_node(&mut early, right);
        assert_eq!(early.root(l), early.root(r), "premise first for {left:?}");
        let (l, result) = value_node(&mut graph, left);
        let (r, _) = value_node(&mut graph, right);
        let mut reverse = graph.clone();
        graph.join(rule, (x, y));
        assert_eq!(
            graph.root(l),
            graph.root(r),
            "application first for {left:?}"
        );
        assert_ne!(
            reverse.root(l),
            reverse.root(r),
            "leaked equality for {left:?}"
        );
        reverse.join(result, (l, r));
        assert_ne!(
            reverse.root(x),
            reverse.root(y),
            "invalid converse for {left:?}"
        );
    }

    #[test]
    fn float_identity_substitutes_but_ieee_comparison_is_only_a_predicate() {
        use crate::kernel::{
            ComparisonOperator as Op, FloatBinaryOperator as B, FloatClassification as Class,
        };
        let _session = crate::kernel::VerificationSession::enter();
        for (format, carrier, sign, nan) in [
            (
                KernelFloatType::Float32,
                MachineIntegerType::UInt32,
                1u128 << 31,
                0x7fc00001,
            ),
            (
                KernelFloatType::Float64,
                MachineIntegerType::UInt64,
                1u128 << 63,
                0x7ff8000000000001,
            ),
        ] {
            let ty = KernelType::Program(format.program_type());
            let [x, y, z] = [987_410, 987_411, 987_412]
                .map(|id| KernelTerm::variable(ty.clone(), Variable(id)));
            for op in [B::Add, B::Subtract, B::Multiply, B::Divide] {
                for i in 0..2 {
                    let [a, b] = [&x, &y].map(|v| {
                        KernelTerm::float_binary(
                            format,
                            op,
                            if i == 0 {
                                [v.clone(), z.clone()]
                            } else {
                                [z.clone(), v.clone()]
                            },
                        )
                        .unwrap()
                    });
                    check_substitution([&x, &y], [&a, &b]);
                }
            }
            let [a, b] = [&x, &y]
                .map(|v| KernelTerm::float_classify(format, Class::Finite, v.clone()).unwrap());
            check_substitution([&x, &y], [&a, &b]);
            let [a, b] = [&x, &y].map(|v| {
                KernelTerm::numeric_float_convert(
                    ProgramType::Int32,
                    format.program_type(),
                    v.clone(),
                )
                .unwrap()
            });
            check_substitution([&x, &y], [&a, &b]);

            let mut graph = TermClasses::default();
            let ieee = |a: &KernelTerm, b: &KernelTerm| {
                KernelTerm::float_compare(format, Op::Equal, [a.clone(), b.clone()]).unwrap()
            };
            let identity = |a: &KernelTerm, b: &KernelTerm| {
                KernelTerm::float_identity(format, [a.clone(), b.clone()]).unwrap()
            };
            let [zero, negative_zero, nan] =
                [0, sign, nan].map(|bits| format.written_literal(carrier, bits));
            graph.admit_float_predicate(&ieee(&zero, &negative_zero), true);
            assert!(!graph.knows_bool_condition(
                BooleanOperandView::Shared(&identity(&zero, &negative_zero)),
                true
            ));
            assert!(
                graph.knows_bool_condition(BooleanOperandView::Shared(&identity(&nan, &nan)), true)
            );
            assert!(
                !graph.knows_bool_condition(BooleanOperandView::Shared(&ieee(&nan, &nan)), true)
            );
            graph.admit_float_predicate(&ieee(&x, &z), true);
            graph.admit_float_predicate(&identity(&x, &y), true);
            assert!(graph.knows_bool_condition(BooleanOperandView::Shared(&ieee(&y, &z)), true));
            assert!(
                !graph.knows_bool_condition(BooleanOperandView::Shared(&identity(&y, &z)), true)
            );
        }
    }

    #[test]
    fn fresh_declaration_substitutes_at_each_mixed_parameter() {
        use crate::kernel::PureFunctionSignature;
        let _session = crate::kernel::VerificationSession::enter();
        let parameters = vec![
            KernelType::Integer,
            KernelType::Program(ProgramType::Int32),
            KernelType::Algebraic(mix_type()),
            KernelType::Bool,
            KernelType::Program(ProgramType::UInt64),
            KernelType::Program(ProgramType::Float32),
        ];
        let arguments: Vec<_> = parameters
            .iter()
            .enumerate()
            .map(|(i, ty)| KernelTerm::variable(ty.clone(), Variable(987_200 + i as u64)))
            .collect();
        for ty in &parameters {
            let declaration =
                PureFunctionSignature::new("opaque_test".into(), parameters.clone(), ty.clone())
                    .unwrap();
            let left = KernelTerm::call(&declaration, arguments.clone()).unwrap();
            for (position, param) in parameters.iter().enumerate() {
                let mut other = arguments.clone();
                other[position] = KernelTerm::variable(param.clone(), Variable(987_208));
                let right = KernelTerm::call(&declaration, other.clone()).unwrap();
                check_substitution([&arguments[position], &other[position]], [&left, &right]);
            }
        }
    }

    #[test]
    fn every_conditional_input_substitutes_independently() {
        let _session = crate::kernel::VerificationSession::enter();
        for ty in [
            KernelType::Bool,
            KernelType::Integer,
            KernelType::Algebraic(mix_type()),
            KernelType::Program(ProgramType::Int32),
            KernelType::Program(ProgramType::UInt64),
            KernelType::Program(ProgramType::Float32),
        ] {
            let inputs = [
                KernelTerm::variable(KernelType::Bool, Variable(987_101)),
                KernelTerm::variable(ty.clone(), Variable(987_102)),
                KernelTerm::variable(ty, Variable(987_103)),
            ];
            let left = KernelTerm::conditional(inputs.clone()).unwrap();
            for position in 0..3 {
                let mut other = inputs.clone();
                other[position] =
                    KernelTerm::variable(inputs[position].ty().clone(), Variable(987_104));
                let right = KernelTerm::conditional(other.clone()).unwrap();
                check_substitution([&inputs[position], &other[position]], [&left, &right]);
            }
        }
    }

    #[test]
    fn machine_calls_preserve_address_arguments_without_exporting_them() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = |id| {
            let address = KernelTerm::shared_pointer_address_observation(
                MachineIntegerType::UInt64,
                Address::symbolic(Variable(id)).shared().clone(),
                crate::kernel::AddressObjectClass::NONE,
            );
            KernelTerm::declared_call(
                KernelType::Program(ProgramType::UInt64),
                "observe_address".into(),
                vec![address],
                KernelType::Program(ProgramType::UInt64),
            )
        };
        let mut graph = TermClasses::default();
        let exports = KernelTermExport::machine_export_count();
        let first = graph.intern_shared_machine(&call(995_851), W::Bits64);
        assert_ne!(
            first,
            graph.intern_shared_machine(&call(995_852), W::Bits64)
        );
        assert_eq!(
            first,
            graph.intern_shared_machine(&call(995_851), W::Bits64)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// A machine root, a pointer and an array over that pointer.
    pub(super) fn root_call_arguments(base: u64) -> Vec<KernelTerm> {
        let machine = folded_add(int32_variable(base), int32_variable(base + 1));
        let pointer = KernelTerm::shared_pointer_value(
            Pointer::new(
                Address::symbolic(Variable(base + 2)),
                ProgramType::Int32Pointer,
            )
            .shared()
            .clone(),
        );
        let array =
            KernelTerm::shared_array_reference(None, pointer.clone(), ProgramType::Int32).unwrap();
        vec![machine, pointer, array]
    }

    #[test]
    fn boolean_argument_uses_the_byte_class_with_its_own_tag() {
        use crate::kernel::{RetainedBool, VerificationSession};
        let _session = VerificationSession::enter();
        let mut classes = TermClasses::default();
        let guard = C::variable(Variable(1_048_149));
        let value = ProgramValue::Bool(RetainedBool::cast(MachineIntegerType::UInt8, &guard));
        let ProgramValue::Bool(byte) = &value else {
            unreachable!()
        };
        let exports = KernelTermExport::machine_export_count();
        let id = classes.intern_expression(Work::Value(&value));
        let carrier = classes.intern_shared_machine(byte.operand_root(), W::Bits8);
        let mut tagged = |ty| {
            let tag = classes.intern_node(Node::ArgumentTag(ArgumentTag::Value(ty)));
            classes.intern_node(Node::Apply(tag, carrier))
        };
        assert_eq!(id, tagged(ProgramType::Bool));
        assert_ne!(id, tagged(ProgramType::UInt8));
        assert!(!byte.operand_root().has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// A Boolean call read from its root gets the class of its exported
    /// application, in either interning order, and exports no argument.
    #[test]
    fn root_bool_calls_share_their_exported_application_class() {
        for root_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let arguments = root_call_arguments(992_101);
            let call =
                KernelTerm::fixture_call(KernelType::Bool, "root_guard".into(), arguments.clone());
            assert!(call.written_boolean_application().is_none());
            let mut graph = TermClasses::default();
            let from_root = |graph: &mut TermClasses| {
                let node = graph
                    .bool_atom_node(BooleanOperandView::Shared(&call))
                    .unwrap();
                assert!(
                    !root_first
                        || arguments
                            .iter()
                            .all(|argument| !argument.has_cached_native_argument())
                );
                node
            };
            let (root, exported) = if root_first {
                let root = from_root(&mut graph);
                let application = KernelTermExport::written_boolean_call(&call).unwrap();
                (root, graph.intern_bool_call(&application))
            } else {
                let application = KernelTermExport::written_boolean_call(&call).unwrap();
                let exported = graph.intern_bool_call(&application);
                (from_root(&mut graph), exported)
            };
            assert_eq!(graph.root(root), graph.root(exported));
        }
    }

    /// `Mix = Leaf | Node(Int32, UInt64, Integer, Mix, Int32*)`.
    pub(super) fn mix_type() -> crate::kernel::AlgebraicType {
        use crate::kernel::{AlgebraicType, AlgebraicValueType, AlgebraicVariantType};
        let nominal = AlgebraicValueType::application("Mix".into(), vec![]);
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
            AlgebraicVariantType {
                name: "Leaf".into(),
                fields: vec![],
            },
            AlgebraicVariantType {
                name: "Node".into(),
                fields: vec![
                    AlgebraicValueType::Program(ProgramType::Int32),
                    AlgebraicValueType::Program(ProgramType::UInt64),
                    AlgebraicValueType::Integer,
                    nominal.clone(),
                    AlgebraicValueType::Program(ProgramType::Int32Pointer),
                ],
            },
        ]
        .into();
        AlgebraicType::test_definition(nominal, variants)
    }

    /// A `Node` whose fields have every field kind, `depth` levels deep,
    /// ending in an algebraic variable; each level is `base + 8 * level`.
    pub(super) fn mix_value(base: u64, depth: u64) -> crate::kernel::AlgebraicTerm {
        use crate::kernel::{AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, IntegerTerm};
        let ty = mix_type();
        let mut value = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(base + 8 * depth)),
        };
        for level in (0..depth).rev() {
            let at = base + 8 * level;
            value = AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Node".into(),
                    fields: vec![
                        AlgebraicValue::Program(int32_value(folded_add(
                            int32_variable(at),
                            int32_literal(1),
                        ))),
                        AlgebraicValue::Program(ProgramValue::UInt64(
                            crate::kernel::RetainedUInt64::from_declared_variable(Variable(at + 1))
                                .expect("declared variable"),
                        )),
                        AlgebraicValue::Integer(IntegerTerm::Variable(Variable(at + 2))),
                        AlgebraicValue::Algebraic(value),
                        AlgebraicValue::Program(ProgramValue::typed_pointer(
                            Address::symbolic(Variable(at + 3)),
                            ProgramType::Int32Pointer,
                        )),
                    ],
                },
            };
        }
        value
    }

    /// Call arguments of every root kind: a machine root, a pointer, an
    /// array, an Integer variable and two algebraic values.
    pub(super) fn mixed_call_arguments(base: u64, depth: u64) -> Vec<KernelTerm> {
        let mut arguments = root_call_arguments(base);
        arguments.push(KernelTerm::variable(
            KernelType::Integer,
            Variable(base + 4),
        ));
        arguments.push(KernelTermImport::default().algebraic(&mix_value(base + 8, depth)));
        arguments.push(KernelTermImport::default().algebraic(&mix_value(base + 8, 0)));
        // A root holding a written algebraic argument.
        arguments.push(KernelTerm::observed_written_argument_for_test(
            crate::kernel::PureFunctionArgument::algebraic(mix_value(base + 400, 1)),
        ));
        arguments.extend(
            mix_subroots(base + 500)
                .iter()
                .map(|value| KernelTermImport::default().algebraic(value)),
        );
        arguments
    }

    /// A call over a binder and a machine word, a conditional, a match
    /// binding every field kind, and a memory read, all of type `Mix`.
    pub(super) fn mix_subroots(base: u64) -> [crate::kernel::AlgebraicTerm; 4] {
        use crate::kernel::{
            AlgebraicResultMatchArm, AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, IntegerTerm,
            PureFunctionArgument, SharedMachineIntegerTerm,
        };
        let ty = mix_type();
        let term = |node| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node,
        };
        let variable = |id: u64| term(AlgebraicTermNode::Variable(Variable(id)));
        let leaf = term(AlgebraicTermNode::Constructor {
            variant: "Leaf".into(),
            fields: vec![],
        });
        let call = term(AlgebraicTermNode::PureFunctionApplication {
            name: "grow".into(),
            arguments: vec![
                PureFunctionArgument::algebraic(variable(base)),
                PureFunctionArgument::from(
                    SharedMachineIntegerTerm::observe_shared(
                        MachineIntegerType::Int32,
                        int32_variable(base + 1),
                    )
                    .expect("declared int32 variable"),
                ),
            ],
        });
        let conditional = term(AlgebraicTermNode::If {
            condition: crate::kernel::StoredConditionTerm::machine_compare(
                MachineIntegerType::Int32,
                crate::kernel::CompareRelation::Equal,
                [Shared(&int32_variable(base + 2)), Shared(&int32_literal(0))],
            ),
            then_term: Box::new(variable(base + 3)),
            else_term: Box::new(leaf.clone()),
        });
        let matched = term(AlgebraicTermNode::Match {
            scrutinee: Box::new(variable(base + 4)),
            arms: vec![
                AlgebraicResultMatchArm {
                    variant: "Leaf".into(),
                    bindings: vec![],
                    body: leaf,
                    binding_names: Default::default(),
                },
                AlgebraicResultMatchArm {
                    variant: "Node".into(),
                    bindings: vec![
                        AlgebraicValue::Program(ProgramValue::int32_variable(Variable(base + 5))),
                        AlgebraicValue::Program(ProgramValue::UInt64(
                            crate::kernel::RetainedUInt64::from_declared_variable(Variable(
                                base + 6,
                            ))
                            .expect("declared variable"),
                        )),
                        AlgebraicValue::Integer(IntegerTerm::Variable(Variable(base + 7))),
                        AlgebraicValue::Algebraic(variable(base + 8)),
                        AlgebraicValue::Program(ProgramValue::Pointer(Pointer::new(
                            Address::symbolic(Variable(base + 9)),
                            ProgramType::Int32Pointer,
                        ))),
                    ],
                    body: variable(base + 8),
                    binding_names: Default::default(),
                },
            ],
        });
        let read = term(AlgebraicTermNode::MemoryLoad {
            point: crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory(
                crate::kernel::SymbolicMemory::new(),
            )),
            pointer: Box::new(Address::symbolic(Variable(base + 10))),
        });
        [call, conditional, matched, read]
    }

    /// Boolean and machine calls whose arguments include algebraic values
    /// get the class of their exported application, in either order.
    #[test]
    fn root_calls_with_algebraic_arguments_share_their_exported_class() {
        for root_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let arguments = mixed_call_arguments(993_101, 3);
            let call =
                KernelTerm::fixture_call(KernelType::Bool, "root_guard".into(), arguments.clone());
            let mut graph = TermClasses::default();
            let bool_application = || KernelTermExport::written_boolean_call(&call).unwrap();
            let machine_application = || {
                SharedPureApplication::intern(
                    "root_word".into(),
                    KernelTermExport::default().machine_call_arguments(&arguments),
                )
            };
            let pairs = if root_first {
                let roots = [
                    graph
                        .bool_atom_node(BooleanOperandView::Shared(&call))
                        .unwrap(),
                    graph.intern_retained_machine_call("root_word", &arguments, W::Bits32),
                ];
                let exported = [
                    graph.intern_bool_call(&bool_application()),
                    graph.intern_captured_machine_call(&machine_application(), W::Bits32),
                ];
                [(roots[0], exported[0]), (roots[1], exported[1])]
            } else {
                let exported = [
                    graph.intern_bool_call(&bool_application()),
                    graph.intern_captured_machine_call(&machine_application(), W::Bits32),
                ];
                let roots = [
                    graph
                        .bool_atom_node(BooleanOperandView::Shared(&call))
                        .unwrap(),
                    graph.intern_retained_machine_call("root_word", &arguments, W::Bits32),
                ];
                [(roots[0], exported[0]), (roots[1], exported[1])]
            };
            for (root, exported) in pairs {
                assert_eq!(
                    graph.root(root),
                    graph.root(exported),
                    "root_first={root_first}"
                );
            }
        }
    }

    /// An algebraic value already interned from one root is found by its
    /// storage key from another root of the same value, without a walk.
    #[test]
    fn equal_algebraic_roots_share_one_memoized_class() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = mix_value(995_101, 6);
        let roots = [
            KernelTermImport::default().algebraic(&value),
            KernelTermImport::default().algebraic(&value),
        ];
        let call = |root: &KernelTerm| {
            KernelTerm::fixture_call(KernelType::Bool, "root_guard".into(), vec![root.clone()])
        };
        let calls = [call(&roots[0]), call(&roots[1])];
        let mut graph = TermClasses::default();
        let (first, first_work) = crate::instrumentation::measure_deterministic_work(|| {
            graph
                .bool_atom_node(BooleanOperandView::Shared(&calls[0]))
                .unwrap()
        });
        let (second, second_work) = crate::instrumentation::measure_deterministic_work(|| {
            graph
                .bool_atom_node(BooleanOperandView::Shared(&calls[1]))
                .unwrap()
        });
        assert_eq!(graph.root(first), graph.root(second));
        assert!(
            second_work * 4 < first_work,
            "first={first_work}, second={second_work}"
        );
    }

    mod scaling_tests {
        include!("../../../scaling_tests/kernel/equality_graph/terms/congruence.rs");
    }
}
