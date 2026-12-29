//! Cross-format relations between machine operators and conversions
//! (`design/machine-integers.md`, Decisions, 2026-10-29, "Every format its
//! own nodes").
//!
//! A conversion and an operator meet in the e-graph as nodes of their own
//! formats, and three rules relate them where they meet:
//!
//! - **R-dist.** For a conversion `C` to a format no wider than its source,
//!   `C(a op b) == C(a) op C(b)` for the sign-free operators `+ - * & | ^`,
//!   `C(~a) == ~C(a)`, and `C(a << k) == C(a) << k` for a constant count `k`
//!   below the destination's width, or any count when `C` is σ. Sign-free operators compute modulo
//!   `2^w`, and reduction to fewer bits is a ring homomorphism that commutes
//!   with the bitwise operators bit by bit, so the destination's operator
//!   over the converted operands has the converted value.
//! - **R-comp.** A conversion of a conversion is one conversion
//!   `Cast(S -> D, x)` when the inner one preserves its operand's value and
//!   the outer reads exactly the inner's format, or when the outer keeps no
//!   more bits than the intermediate and the source has a full-width carrier.
//!   For narrow source carriers, it must also keep no more bits than the
//!   source. Every conversion keeps its operand's low bits, and a
//!   value-preserving one keeps the value.
//! - **R0.** A conversion between the signed and unsigned formats of one
//!   width is a bijection: the conversion back of its result is in its
//!   operand's class, so equality carries across it by congruence. An 8- or
//!   16-bit value is native, a value of its own width, so R0 and R-comp
//!   apply at every width. The two 32-bit widenings of one narrow class
//!   are two nodes; where both exist, the later is σ of the earlier
//!   (`relate_siblings`, R-comp read backwards).
//!
//! Each rule fires where a conversion node and an operator or conversion
//! node meet in one class: when either is interned, and when a union brings
//! them together. Every class keeps at most one operator per format and
//! operator, one conversion per kind applied to it, and one conversion per
//! kind it holds, so a firing interns at most three nodes and one union, a
//! union fires a bounded number of pairs, and each pair fires once.
//!
//! The 32-bit operators are word operators: an `int32` and a `uint32`
//! operator of one kind are one e-graph operator over their operands'
//! classes, so they read either 32-bit format here. This is a deliberate
//! equivalence in reasoning: the terms keep their formats, and the e-graph
//! relates them (`design/machine-integers.md`, Stage 3). σ at 32 bits is a node
//! of its own (step 4b), so R-dist distributes it over them and R0 inverts
//! it. A narrow widening into 32 bits is a node of its own width, linked to
//! its operand by value (K8, a relation across widths). The rules act on σ,
//! on the 64-bit conversions (`UInt64FromInt64`, the low word, the
//! extensions), on conversions into and between 8 and 16 bits, on narrow
//! widenings, and on conversions involving 128-bit intermediates.

use super::*;
use crate::kernel::machine_integer::representation;
use crate::kernel::{BitvectorBinaryOp as B, BitvectorUnaryOp as U, MachineUnaryOp};
use crate::kernel::{MachineCastSpelling, cast_op};

/// The format an operator node computes in: the 32-bit word (either 32-bit
/// format's operator of one kind), or one format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum OperatorFormat {
    Word32,
    Format(MachineIntegerType),
}

impl OperatorFormat {
    fn of(format: MachineIntegerType) -> Self {
        if format.bits() == 32 {
            Self::Word32
        } else {
            Self::Format(format)
        }
    }
}

/// A sign-free operator: its result's low bits depend only on its
/// operands' low bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum SignFree {
    Add,
    Subtract,
    Multiply,
    And,
    Or,
    Xor,
    ShiftLeft,
    Not,
}

impl SignFree {
    fn of(op: MachineBinaryOp) -> Option<Self> {
        Some(match op {
            MachineBinaryOp::Add => Self::Add,
            MachineBinaryOp::Subtract => Self::Subtract,
            MachineBinaryOp::Multiply => Self::Multiply,
            MachineBinaryOp::BitwiseAnd => Self::And,
            MachineBinaryOp::BitwiseOr => Self::Or,
            MachineBinaryOp::BitwiseXor => Self::Xor,
            MachineBinaryOp::ShiftLeft => Self::ShiftLeft,
            MachineBinaryOp::Divide | MachineBinaryOp::Remainder | MachineBinaryOp::ShiftRight => {
                return None;
            }
        })
    }

    fn binary(self) -> Option<MachineBinaryOp> {
        Some(match self {
            Self::Add => MachineBinaryOp::Add,
            Self::Subtract => MachineBinaryOp::Subtract,
            Self::Multiply => MachineBinaryOp::Multiply,
            Self::And => MachineBinaryOp::BitwiseAnd,
            Self::Or => MachineBinaryOp::BitwiseOr,
            Self::Xor => MachineBinaryOp::BitwiseXor,
            Self::ShiftLeft => MachineBinaryOp::ShiftLeft,
            Self::Not => return None,
        })
    }
}

/// What a conversion reads: one format, or the 64-bit word of either
/// signedness (`UInt32From64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum CastSource {
    Word64,
    Format(MachineIntegerType),
}

impl CastSource {
    fn bits(self) -> u32 {
        match self {
            Self::Word64 => 64,
            Self::Format(format) => format.bits(),
        }
    }

    /// Whether an operator of `format` computes the bits this conversion
    /// reads.
    fn reads_operator(self, format: OperatorFormat) -> bool {
        self.bits()
            == match format {
                OperatorFormat::Word32 => 32,
                OperatorFormat::Format(format) => format.bits(),
            }
    }

    /// Whether this conversion reads a value of `format` as that value,
    /// with no change of width or signedness. A 32-bit format also reads
    /// the other 32-bit format's word only through σ, which is not exact.
    fn reads_exactly(self, format: MachineIntegerType) -> bool {
        match self {
            Self::Format(source) => source == format,
            Self::Word64 => false,
        }
    }
}

/// A conversion's kind: what it reads and the format it produces.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct CastKey {
    source: CastSource,
    destination: MachineIntegerType,
}

impl CastKey {
    fn truncates(self) -> bool {
        self.destination.bits() <= self.source.bits()
    }

    /// Whether the conversion is a 32-bit widening of an 8- or 16-bit value.
    fn widens_narrow(self) -> bool {
        matches!(self.source, CastSource::Format(source) if source.bits() < 32)
            && self.destination.bits() == 32
    }

    /// The other 32-bit widening of the same narrow source, if this
    /// conversion is a 32-bit widening of an 8- or 16-bit value.
    fn widening_sibling(self) -> Option<Self> {
        if !self.widens_narrow() {
            return None;
        }
        let destination = if self.destination.is_signed() {
            MachineIntegerType::UInt32
        } else {
            MachineIntegerType::Int32
        };
        Some(Self {
            source: self.source,
            destination,
        })
    }

    /// Whether the conversion keeps its operand's value: a widening into a
    /// format that contains the source.
    fn preserves_value(self) -> bool {
        match self.source {
            CastSource::Format(source) => self.destination.contains(source),
            CastSource::Word64 => false,
        }
    }
}

/// Whether an operator computes in an 8- or 16-bit format.
fn is_narrow_operator(format: OperatorFormat) -> bool {
    matches!(format, OperatorFormat::Format(narrow) if narrow.bits() < 32)
}

/// A machine operator or conversion head, by node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum MachineHead {
    Unary(U),
    Binary(B),
}

/// A relation queued to fire between two nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Relation {
    Distribute,
    Compose,
    Invert,
    Promote,
    Sibling,
}

impl Relation {
    /// Whether firing makes an operator over new conversions of a class's
    /// operands. The other relations put a conversion in a class that
    /// exists or is made once per conversion.
    fn builds_operator(self) -> bool {
        match self {
            Self::Distribute | Self::Promote => true,
            Self::Compose | Self::Invert | Self::Sibling => false,
        }
    }
}

/// How many relations one closure fires in queue order. The largest closure
/// measured in the examples fires 52; one that passes this may be going round
/// a cycle.
const FIRINGS_IN_QUEUE_ORDER: u32 = 512;

/// The queued relations, latest first. A closure that has fired
/// `FIRINGS_IN_QUEUE_ORDER` of them delays each one that builds an operator
/// until no other is queued: a new conversion then first joins the class
/// R-comp or R0 gives it. In a class that holds an operation on its own
/// conversion, as `x` does after `x == int64(uint64(x) - q)`, distributing
/// first converts the new conversion again, without end.
#[derive(Clone, Debug, Default)]
pub(super) struct PendingRelations {
    queued: Vec<(Relation, u64, u64)>,
    delayed: Vec<(Relation, u64, u64)>,
    fired: u32,
}

impl PendingRelations {
    pub(super) fn is_empty(&self) -> bool {
        self.queued.is_empty() && self.delayed.is_empty()
    }

    /// The closure ended: the next one starts its own count.
    pub(super) fn end_closure(&mut self) {
        self.fired = 0;
    }

    fn push(&mut self, relation: (Relation, u64, u64)) {
        if self.fired >= FIRINGS_IN_QUEUE_ORDER && relation.0.builds_operator() {
            self.delayed.push(relation);
        } else {
            self.queued.push(relation);
        }
    }

    fn pop(&mut self) -> Option<(Relation, u64, u64)> {
        let next = self.queued.pop().or_else(|| self.delayed.pop())?;
        self.fired = self.fired.saturating_add(1);
        if self.fired == FIRINGS_IN_QUEUE_ORDER {
            (self.delayed, self.queued) = std::mem::take(&mut self.queued)
                .into_iter()
                .partition(|(relation, _, _)| relation.builds_operator());
        }
        Some(next)
    }
}

/// A machine application, read structurally: its operand IDs are the ones
/// it was interned with.
enum Decoded {
    Operator {
        format: OperatorFormat,
        op: SignFree,
        left: u64,
        right: Option<u64>,
    },
    Cast {
        key: CastKey,
        operand: u64,
    },
}

/// The 64-bit word a widening of the 32-bit constant `value` is: a
/// conversion from a signed 32-bit format sign-extends, one from an
/// unsigned 32-bit format zero-extends, whichever 64-bit format it names.
/// `None` for any other conversion or operator.
pub(super) fn widened_word32_constant(op: U, value: i32) -> Option<u64> {
    match op {
        cast_op!(Int64From32) | cast_op!(UInt64FromInt32) => Some(i64::from(value) as u64),
        cast_op!(UInt64From32) | cast_op!(Int64FromUInt32) => Some(u64::from(value as u32)),
        _ => None,
    }
}

fn cast_key_of_unary(op: U) -> Option<CastKey> {
    use MachineIntegerType as Ty;
    let (source, destination) = match op {
        U::Cast {
            spelling: MachineCastSpelling::Generic,
            from: source,
            to: destination,
        } => (CastSource::Format(source), destination),
        cast_op!(UInt32From64) => (CastSource::Word64, Ty::UInt32),
        cast_op!(UInt64FromInt64) => (CastSource::Format(Ty::Int64), Ty::UInt64),
        cast_op!(Int64From32) => (CastSource::Format(Ty::Int32), Ty::Int64),
        cast_op!(UInt64From32) => (CastSource::Format(Ty::UInt32), Ty::UInt64),
        cast_op!(Int64FromUInt32) => (CastSource::Format(Ty::UInt32), Ty::Int64),
        cast_op!(UInt64FromInt32) => (CastSource::Format(Ty::Int32), Ty::UInt64),
        U::Machine(..) | U::Float32Negate | U::Float64Negate => return None,
    };
    Some(CastKey {
        source,
        destination,
    })
}

impl TermClasses {
    /// Records the head a machine operator or conversion node names, so an
    /// application of it can be read back.
    pub(super) fn retain_machine_head(&mut self, id: u64, node: &Node) {
        let head = match node {
            Node::MachineUnary(op, _) => MachineHead::Unary(*op),
            Node::MachineBinary(op, _) => MachineHead::Binary(*op),
            _ => return,
        };
        self.machine_heads.insert(id, head);
    }

    fn decode_machine(&self, id: u64) -> Option<Decoded> {
        let operator = |format, op, left, right| {
            Some(Decoded::Operator {
                format,
                op,
                left,
                right,
            })
        };
        match *self.written_application(id)? {
            Application::Int32Add(left, right) => {
                operator(OperatorFormat::Word32, SignFree::Add, left, Some(right))
            }
            Application::Int32Binary(Int32Binary::BitwiseXor, left, right) => {
                operator(OperatorFormat::Word32, SignFree::Xor, left, Some(right))
            }
            Application::Int32Binary(Int32Binary::Other(format, op), left, right)
                if format.bits() == 32 =>
            {
                operator(OperatorFormat::Word32, SignFree::of(op)?, left, Some(right))
            }
            Application::Int32Unary(Int32Unary::Not, value) => {
                operator(OperatorFormat::Word32, SignFree::Not, value, None)
            }
            Application::Int32Unary(Int32Unary::Cast(source, destination), operand) => {
                Some(Decoded::Cast {
                    key: CastKey {
                        source: CastSource::Format(source),
                        destination,
                    },
                    operand,
                })
            }
            Application::UInt64Binary(op, left, right) => {
                let op = match op {
                    UInt64Binary::Add => SignFree::Add,
                    UInt64Binary::Subtract => SignFree::Subtract,
                    UInt64Binary::Multiply => SignFree::Multiply,
                    UInt64Binary::And => SignFree::And,
                    UInt64Binary::Or => SignFree::Or,
                    UInt64Binary::Xor => SignFree::Xor,
                    UInt64Binary::Divide | UInt64Binary::Remainder => return None,
                };
                operator(
                    OperatorFormat::Format(MachineIntegerType::UInt64),
                    op,
                    left,
                    Some(right),
                )
            }
            Application::Apply(function, argument) => {
                if let Some(head) = self.machine_heads.get(&function) {
                    return match *head {
                        MachineHead::Unary(U::Machine(format, MachineUnaryOp::BitwiseNot)) => {
                            operator(OperatorFormat::of(format), SignFree::Not, argument, None)
                        }
                        MachineHead::Unary(op) => Some(Decoded::Cast {
                            key: cast_key_of_unary(op)?,
                            operand: argument,
                        }),
                        MachineHead::Binary(_) => None,
                    };
                }
                let Some(Application::Apply(head, left)) =
                    self.written_application(function).copied()
                else {
                    return None;
                };
                let Some(MachineHead::Binary(B::Machine(format, op))) =
                    self.machine_heads.get(&head).copied()
                else {
                    return None;
                };
                // Distribution currently requires a promoted 32-bit count.
                let op = SignFree::of(op)
                    .filter(|op| *op != SignFree::ShiftLeft || format.bits() <= 32)?;
                operator(OperatorFormat::of(format), op, left, Some(argument))
            }
            _ => None,
        }
    }

    /// Evaluate the low bits by the same rule as a literal operation. A
    /// shift can have a promoted count. Signed definedness is a separate
    /// obligation, just as for a 32-bit word.
    fn narrow_result(
        &self,
        format: MachineIntegerType,
        op: SignFree,
        left: u64,
        right: Option<u64>,
    ) -> Option<u128> {
        let a = u128::from(*self.narrow_constants.get(&left)?);
        if op == SignFree::Not {
            return Some(!a & format.mask());
        }
        let right = right?;
        let b = match self.narrow_constants.get(&right) {
            Some(bits) => *bits,
            None if op == SignFree::ShiftLeft => *self.int32_constants.get(&right)? as u32,
            None => return None,
        };
        op.binary()?.evaluate_modular(format, a, u128::from(b))
    }

    /// Indexes `id` if it is a machine operator or conversion, and fires the
    /// relations it meets. Called whenever the application is (re)indexed.
    pub(super) fn relate_machine_application(
        &mut self,
        id: u64,
        first: bool,
        pending: &mut PendingUnions,
    ) {
        let Some(decoded) = self.decode_machine(id) else {
            return;
        };
        match decoded {
            Decoded::Operator {
                format,
                op,
                left,
                right,
            } => {
                if let OperatorFormat::Format(ty) = format
                    && ty.bits() < 32
                {
                    // Apply(Apply(op, left), right) has no direct edge from
                    // left to the result. Track it too, so either operand
                    // learning a constant suffices, even without a prior
                    // query for a promoted form of this expression.
                    let left = self.root(left);
                    let right = right.map(|id| self.root(id));
                    if first {
                        self.register_constant_use(left, id);
                        if let Some(right) = right {
                            self.register_constant_use(right, id);
                        }
                    }
                    if let Some(bits) = self.narrow_result(ty, op, left, right) {
                        let literal = self.intern_node(Node::literal(ty, bits));
                        pending.push(MergeRule::WordIdentity, (id, literal));
                    }
                }
                let class = self.root(id);
                // Rule N on demand: a native narrow operator meets C's
                // spelling of it through R-dist and R-comp already; its
                // promoted word is needed only where its class is widened,
                // or for a shift, whose symbolic count R-dist cannot move.
                if is_narrow_operator(format)
                    && (op == SignFree::ShiftLeft
                        || self
                            .casts_of_class
                            .get(&class)
                            .is_some_and(|casts| casts.keys().any(|key| key.widens_narrow())))
                {
                    self.queue_machine_relation(Relation::Promote, id, id);
                }
                let mut operators = self
                    .class_operators
                    .get(&class)
                    .cloned()
                    .unwrap_or_default();
                if operators.contains_key(&(format, op)) {
                    return;
                }
                operators.insert((format, op), id);
                self.class_operators.insert(class, operators);
                for (_, cast) in self
                    .casts_of_class
                    .get(&class)
                    .cloned()
                    .unwrap_or_default()
                    .iter()
                {
                    self.queue_machine_relation(Relation::Distribute, *cast, id);
                }
            }
            Decoded::Cast { key, operand } => {
                let operand = self.root(operand);
                let mut casts = self
                    .casts_of_class
                    .get(&operand)
                    .cloned()
                    .unwrap_or_default();
                if !casts.contains_key(&key) {
                    casts.insert(key, id);
                    self.casts_of_class.insert(operand, casts.clone());
                }
                // Both 32-bit widenings of one narrow class: σ relates them.
                if let Some(sibling) = key.widening_sibling().and_then(|other| casts.get(&other))
                    && *sibling != id
                {
                    self.queue_machine_relation(Relation::Sibling, id, *sibling);
                }
                for (_, operator) in self
                    .class_operators
                    .get(&operand)
                    .cloned()
                    .unwrap_or_default()
                    .iter()
                {
                    self.queue_machine_relation(Relation::Distribute, id, *operator);
                }
                if key.widens_narrow() {
                    for (&(format, _), operator) in self
                        .class_operators
                        .get(&operand)
                        .cloned()
                        .unwrap_or_default()
                        .iter()
                    {
                        if is_narrow_operator(format) {
                            self.queue_machine_relation(Relation::Promote, *operator, *operator);
                        }
                    }
                }
                for (_, inner) in self
                    .class_casts
                    .get(&operand)
                    .cloned()
                    .unwrap_or_default()
                    .iter()
                {
                    self.queue_machine_relation(Relation::Compose, id, *inner);
                }
                let class = self.root(id);
                let mut members = self.class_casts.get(&class).cloned().unwrap_or_default();
                if !members.contains_key(&key) {
                    members.insert(key, id);
                    self.class_casts.insert(class, members);
                }
                for (_, outer) in self
                    .casts_of_class
                    .get(&class)
                    .cloned()
                    .unwrap_or_default()
                    .iter()
                {
                    self.queue_machine_relation(Relation::Compose, *outer, id);
                }
                self.queue_machine_relation(Relation::Invert, id, operand);
            }
        }
    }

    /// Moves the machine relation indexes of `moved` into `kept`, firing the
    /// pairs the union brings together: a conversion of `kept` with an
    /// operator or conversion `moved` holds. The conversions of `moved` are
    /// its uses, which the union reindexes.
    pub(super) fn merge_machine_relations(&mut self, moved: u64, kept: u64) {
        let outer = self.casts_of_class.get(&kept).cloned().unwrap_or_default();
        if let Some(operators) = self.class_operators.get(&moved).cloned() {
            self.class_operators.remove(&moved);
            let mut kept_operators = self.class_operators.get(&kept).cloned().unwrap_or_default();
            for (key, operator) in operators.iter() {
                crate::instrumentation::record_deterministic_work(1);
                if kept_operators.contains_key(key) {
                    continue;
                }
                kept_operators.insert(*key, *operator);
                for (cast_key, cast) in outer.iter() {
                    self.queue_machine_relation(Relation::Distribute, *cast, *operator);
                    if cast_key.widens_narrow() && is_narrow_operator(key.0) {
                        self.queue_machine_relation(Relation::Promote, *operator, *operator);
                    }
                }
            }
            self.class_operators.insert(kept, kept_operators);
        }
        if let Some(members) = self.class_casts.get(&moved).cloned() {
            self.class_casts.remove(&moved);
            let mut kept_members = self.class_casts.get(&kept).cloned().unwrap_or_default();
            for (key, inner) in members.iter() {
                crate::instrumentation::record_deterministic_work(1);
                if kept_members.contains_key(key) {
                    continue;
                }
                kept_members.insert(*key, *inner);
                for (_, cast) in outer.iter() {
                    self.queue_machine_relation(Relation::Compose, *cast, *inner);
                }
            }
            self.class_casts.insert(kept, kept_members);
        }
        self.casts_of_class.remove(&moved);
    }

    fn queue_machine_relation(&mut self, relation: Relation, first: u64, second: u64) {
        let key = match relation {
            Relation::Invert | Relation::Promote => (first, first),
            _ => (first, second),
        };
        if !self.fired_machine_relations.contains(&key) {
            self.pending_machine_relations
                .push((relation, first, second));
        }
    }

    /// Fires one queued relation. A firing interns nodes, whose registration
    /// queues further relations rather than firing them, so a long operator
    /// chain under a conversion is a loop, not a recursion; and the closing
    /// loop makes the firing's unions before the next relation, so a node
    /// the next one interns names its operands' classes, which have
    /// settled. Only the outermost closing loop fires.
    pub(super) fn fire_machine_relation(&mut self, pending: &mut PendingUnions) {
        if self.relating_machine_terms {
            return;
        }
        let Some((relation, first, second)) = self.pending_machine_relations.pop() else {
            return;
        };
        self.relating_machine_terms = true;
        match relation {
            Relation::Distribute => self.distribute(first, second, pending),
            Relation::Compose => self.compose(first, second, pending),
            Relation::Invert => self.invert(first, second, pending),
            Relation::Promote => self.promote(first, pending),
            Relation::Sibling => self.relate_siblings(first, second, pending),
        }
        self.relating_machine_terms = false;
    }

    /// R-dist for the conversion `cast` over a class holding `operator`.
    fn distribute(&mut self, cast: u64, operator: u64, pending: &mut PendingUnions) {
        if self.fired_machine_relations.contains(&(cast, operator)) {
            return;
        }
        let (
            Some(Decoded::Cast { key, .. }),
            Some(Decoded::Operator {
                format,
                op,
                left,
                right,
            }),
        ) = (self.decode_machine(cast), self.decode_machine(operator))
        else {
            return;
        };
        if !key.truncates() || !key.source.reads_operator(format) {
            return;
        }
        let destination_bits = key.destination.bits();
        // σ keeps the width, and a 32-bit shift is one word operator at
        // either format, so σ distributes over a shift by any count; a
        // narrowing only over a constant count below its width.
        if op == SignFree::ShiftLeft && destination_bits < key.source.bits() {
            let count =
                right.and_then(|count| self.int32_constants.get(&self.root(count)).copied());
            if !count.is_some_and(|count| count >= 0 && (count as u32) < destination_bits) {
                return;
            }
        }
        self.fired_machine_relations = self.fired_machine_relations.with_value((cast, operator));
        crate::instrumentation::record_deterministic_work(1);
        let Some(left) = self.convert_like(cast, self.root(left), pending) else {
            return;
        };
        let right = match (op, right) {
            (SignFree::ShiftLeft, Some(count)) => Some(self.root(count)),
            (_, Some(right)) => match self.convert_like(cast, self.root(right), pending) {
                Some(right) => Some(right),
                None => return,
            },
            (_, None) => None,
        };
        if let Some(result) =
            self.intern_machine_operator(OperatorFormat::of(key.destination), op, left, right)
        {
            // The distributed operator is the narrowing `cast` of a wider
            // one: it has its promoted spelling, so rule N does not fire on
            // it. Firing would spell the word again over fresh narrowings of
            // its operands, before R-comp merges them, without end.
            self.fired_machine_relations =
                self.fired_machine_relations.with_value((result, result));
            pending.push(MergeRule::Distribution, (cast, result));
        }
    }

    /// R-comp for the conversion `outer` over a class holding the
    /// conversion `inner`.
    fn compose(&mut self, outer: u64, inner: u64, pending: &mut PendingUnions) {
        if outer == inner || self.fired_machine_relations.contains(&(outer, inner)) {
            return;
        }
        let (
            Some(Decoded::Cast { key: outer_key, .. }),
            Some(Decoded::Cast {
                key: inner_key,
                operand,
            }),
        ) = (self.decode_machine(outer), self.decode_machine(inner))
        else {
            return;
        };
        let CastSource::Format(source) = inner_key.source else {
            // The low word is one legacy node at either 32-bit destination
            // (`conversion::lower`'s `LowWord`), a word of no signedness, so
            // σ of a low word is that low word.
            if let CastSource::Format(outer_source) = outer_key.source
                && crate::kernel::is_sign_cast32(outer_source, outer_key.destination)
                && !self.fired_machine_relations.contains(&(outer, inner))
            {
                self.fired_machine_relations =
                    self.fired_machine_relations.with_value((outer, inner));
                crate::instrumentation::record_deterministic_work(1);
                pending.push(MergeRule::Composition, (outer, inner));
            }
            return;
        };
        let destination = outer_key.destination;
        let bits = destination.bits();
        let exact =
            inner_key.preserves_value() && outer_key.source.reads_exactly(inner_key.destination);
        let low_bits = bits <= inner_key.destination.bits()
            // A full-width source has canonical bits. Reducing modulo the
            // intermediate width and then a no-wider destination is the
            // direct modular conversion, even when the intermediate changes
            // signedness. Narrow source words need the existing restriction.
            && (bits <= source.bits() || source.bits() >= 32)
            && outer_key.source.bits() == inner_key.destination.bits();
        if !exact && !low_bits {
            return;
        }
        self.fired_machine_relations = self.fired_machine_relations.with_value((outer, inner));
        crate::instrumentation::record_deterministic_work(1);
        let operand = self.root(operand);
        // The low word is one legacy node at either 32-bit destination, a
        // word of no signedness: the low word of a 32-bit value's extension
        // is that value's word, whichever signedness reads it.
        if outer_key.source == CastSource::Word64 && source.bits() == 32 {
            pending.push(MergeRule::Composition, (outer, operand));
            return;
        }
        if let Some(result) = self.intern_conversion(source, destination, operand, pending) {
            pending.push(MergeRule::Composition, (outer, result));
        }
    }

    /// R0 for a conversion between the two signednesses of one width: the
    /// conversion back of `cast` is in `operand`'s class.
    fn invert(&mut self, cast: u64, operand: u64, pending: &mut PendingUnions) {
        let Some(Decoded::Cast { key, .. }) = self.decode_machine(cast) else {
            return;
        };
        let CastSource::Format(source) = key.source else {
            return;
        };
        // A narrow value is native, a value of its own width, so the two
        // signednesses of 8 or 16 bits are a bijection as at 32 and 64.
        if source.bits() != key.destination.bits()
            || source == key.destination
            || self.fired_machine_relations.contains(&(cast, cast))
        {
            return;
        }
        self.fired_machine_relations = self.fired_machine_relations.with_value((cast, cast));
        crate::instrumentation::record_deterministic_work(1);
        let class = self.root(cast);
        if let Some(back) = self.intern_conversion(key.destination, source, class, pending)
            && back != class
        {
            pending.push(MergeRule::Reinterpretation, (back, operand));
        }
    }

    /// The two 32-bit widenings of one narrow class, `widening` interned
    /// after `sibling`: `widening` is σ of `sibling` (R-comp read
    /// backwards, `σ(widen_S(v)) == widen_D(v)`). σ is interned only where
    /// both widenings are, so a class widened at one format pays nothing;
    /// where both are, σ distributes over the sibling's operators (R-dist)
    /// and relates their words. One node and one union per pair.
    fn relate_siblings(&mut self, widening: u64, sibling: u64, pending: &mut PendingUnions) {
        if self.fired_machine_relations.contains(&(widening, sibling))
            || self.fired_machine_relations.contains(&(sibling, widening))
        {
            return;
        }
        let (Some(Decoded::Cast { key, .. }), Some(Decoded::Cast { key: other, .. })) =
            (self.decode_machine(widening), self.decode_machine(sibling))
        else {
            return;
        };
        self.fired_machine_relations = self.fired_machine_relations.with_value((widening, sibling));
        crate::instrumentation::record_deterministic_work(1);
        let sigma = self.intern_application(Application::Int32Unary(
            Int32Unary::Cast(other.destination, key.destination),
            self.root(sibling),
        ));
        pending.push(MergeRule::Reinterpretation, (sigma, widening));
    }

    /// Rule N for the native 8- or 16-bit operator `operator`: it is the
    /// narrowing of the `int32` operator over its operands' widenings, as
    /// C's promotion spells it, `a op b == Cast(int32 -> F, widen(a) op
    /// widen(b))`, and a shift's 32-bit count is the promoted shift's count.
    /// The narrowing is interned as every narrow cast is, with its rule-K7'
    /// word, so the widening of the native operator meets the masked word
    /// operator. Once per operator: at most seven nodes, the cast's word and
    /// two unions. An operator R-dist built is a narrowing already and is
    /// skipped (`distribute` marks it).
    fn promote(&mut self, operator: u64, pending: &mut PendingUnions) {
        if self.fired_machine_relations.contains(&(operator, operator)) {
            return;
        }
        let Some(Decoded::Operator {
            format: OperatorFormat::Format(format),
            op,
            left,
            right,
        }) = self.decode_machine(operator)
        else {
            return;
        };
        if format.bits() >= 32 {
            return;
        }
        self.fired_machine_relations = self
            .fired_machine_relations
            .with_value((operator, operator));
        self.promote_at(operator, format, op, left, right, pending);
        // Both signed and unsigned narrow left shifts compute the same
        // bits, but their promoted operands use different extensions. A
        // symbolic count cannot use R-dist to recover the second spelling.
        if op == SignFree::ShiftLeft && !format.is_signed() {
            self.promote_at(operator, format.signed_of_width(), op, left, right, pending);
        }
    }

    fn promote_at(
        &mut self,
        operator: u64,
        format: MachineIntegerType,
        op: SignFree,
        left: u64,
        right: Option<u64>,
        pending: &mut PendingUnions,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        let widen = |classes: &mut Self, value: u64| {
            let value = classes.root(value);
            classes.intern_application(Application::Int32Unary(
                Int32Unary::Cast(format, MachineIntegerType::Int32),
                value,
            ))
        };
        let left = widen(self, left);
        let right = match (op, right) {
            (SignFree::ShiftLeft, Some(count)) => Some(self.root(count)),
            (_, Some(right)) => Some(widen(self, right)),
            (_, None) => None,
        };
        let Some(word) = self.intern_machine_operator(OperatorFormat::Word32, op, left, right)
        else {
            return;
        };
        // The term constructors order a commutative operator's operands
        // (`bitwise_xor` puts the smaller term first), so C's spelling may
        // have them swapped: the swapped word is the same value.
        let mut swapped = None;
        if let (Some(right), true) = (right, op != SignFree::Subtract && op != SignFree::ShiftLeft)
            && let Some(other) =
                self.intern_machine_operator(OperatorFormat::Word32, op, right, Some(left))
            && self.root(other) != self.root(word)
        {
            pending.push(MergeRule::Promotion, (word, other));
            swapped = Some(other);
        }
        let narrowed =
            self.narrow_cast_parts(MachineIntegerType::Int32, format, self.root(word), pending);
        // R-dist of this narrowing over `word` would only rebuild `operator`
        // from fresh narrowings of the widened operands, which R-comp then
        // folds back: the result is known, so the pair is marked fired.
        // Without this each operator cost a cascade of narrowings and K7'
        // words, a large constant per firing.
        for word in [Some(word), swapped].into_iter().flatten() {
            self.fired_machine_relations =
                self.fired_machine_relations.with_value((narrowed, word));
        }
        pending.push(MergeRule::Promotion, (operator, narrowed));
    }

    /// The conversion `cast` applies, applied to the class `value`.
    fn convert_like(&mut self, cast: u64, value: u64, pending: &mut PendingUnions) -> Option<u64> {
        match *self.written_application(cast)? {
            Application::Int32Unary(Int32Unary::Cast(source, destination), _)
                if representation::narrow_carrier_mask(destination).is_some() =>
            {
                Some(self.narrow_cast_parts(source, destination, value, pending))
            }
            // σ, a node of its own.
            Application::Int32Unary(Int32Unary::Cast(source, destination), _) => {
                Some(self.intern_application(Application::Int32Unary(
                    Int32Unary::Cast(source, destination),
                    value,
                )))
            }
            Application::Apply(function, _) => match self.machine_heads.get(&function).copied()? {
                MachineHead::Unary(U::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                }) if representation::narrow_carrier_mask(destination).is_some() => {
                    Some(self.narrow_cast_parts(source, destination, value, pending))
                }
                MachineHead::Unary(_) => Some(self.apply(function, value)),
                MachineHead::Binary(_) => None,
            },
            _ => None,
        }
    }

    /// The class of `Cast(source -> destination, value)`, interned as the
    /// term's conversion would be (`conversion::lower`). `None` where that
    /// node has no e-graph form here.
    fn intern_conversion(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        pending: &mut PendingUnions,
    ) -> Option<u64> {
        use crate::kernel::machine_integer::conversion::{self, ConversionLowering as L};
        let unary = |classes: &mut Self, op: U, width: crate::kernel::CarrierWidth| {
            let head = classes.intern_node(Node::MachineUnary(op, width));
            classes.apply(head, value)
        };
        Some(
            match conversion::lower(source, destination, conversion::ConversionPolicy::Modular)
                .lowering
            {
                L::Identity => value,
                // σ is a node of its own, as the term arena interns it.
                L::SignCast => self.intern_application(Application::Int32Unary(
                    Int32Unary::Cast(source, destination),
                    value,
                )),
                L::Cast if representation::narrow_carrier_mask(destination).is_some() => {
                    self.narrow_cast_parts(source, destination, value, pending)
                }
                // A 32-bit widening of a narrow value: a node of its own,
                // over an operand of the narrow width.
                L::Cast if source.bits() < 32 && destination.bits() == 32 => {
                    self.intern_node(Node::App(Application::Int32Unary(
                        Int32Unary::Cast(source, destination),
                        value,
                    )))
                }
                L::Cast => unary(
                    self,
                    U::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: source,
                        to: destination,
                    },
                    crate::kernel::CarrierWidth::of_machine_type(destination),
                ),
                L::LowWord => unary(
                    self,
                    U::legacy_cast(MachineCastSpelling::UInt32From64),
                    crate::kernel::CarrierWidth::Bits32,
                ),
                L::Extend64 => {
                    let op = match (destination.is_signed(), source.is_signed()) {
                        (true, true) => U::legacy_cast(MachineCastSpelling::Int64From32),
                        (true, false) => U::legacy_cast(MachineCastSpelling::Int64FromUInt32),
                        (false, true) => U::legacy_cast(MachineCastSpelling::UInt64FromInt32),
                        (false, false) => U::legacy_cast(MachineCastSpelling::UInt64From32),
                    };
                    unary(self, op, crate::kernel::CarrierWidth::Bits64)
                }
                // `int64_from_uint64_bits` names the same 64-bit word.
                L::Reinterpret64 if destination.is_signed() => value,
                L::Reinterpret64 => unary(
                    self,
                    U::legacy_cast(MachineCastSpelling::UInt64FromInt64),
                    crate::kernel::CarrierWidth::Bits64,
                ),
            },
        )
    }

    /// The class of `left op right` at `format`, interned as the term's
    /// operator would be (`congruence`'s machine terms). `None` where the
    /// operator has no e-graph form at that format.
    fn intern_machine_operator(
        &mut self,
        format: OperatorFormat,
        op: SignFree,
        left: u64,
        right: Option<u64>,
    ) -> Option<u64> {
        use crate::kernel::CarrierWidth as W;
        let format = match format {
            OperatorFormat::Word32 => MachineIntegerType::Int32,
            OperatorFormat::Format(format) => format,
        };
        let width = W::native(format);
        if let Some(right) = right {
            if op == SignFree::ShiftLeft && format.bits() > 32 {
                // A promoted 32-bit count cannot be silently widened.
                return None;
            }
            return Some(self.intern_binary_operation(format, op.binary()?, width, left, right));
        }
        if op != SignFree::Not {
            return None;
        }
        let node = if width == W::Bits32 {
            Node::App(Application::Int32Unary(Int32Unary::Not, left))
        } else {
            let head = self.intern_node(Node::MachineUnary(
                U::Machine(format, MachineUnaryOp::BitwiseNot),
                width,
            ));
            Node::App(Application::Apply(head, left))
        };
        Some(self.intern_node(node))
    }
}
