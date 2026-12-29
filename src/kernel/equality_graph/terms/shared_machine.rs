//! Register shared machine operands without exporting boxed prefixes.
//! All graph inputs use the same operator nodes and observation widths.
use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::{
    BitvectorBinaryOp as B, CarrierWidth as W, KernelMachineLiteral as L, KernelTerm,
    KernelTermNode as N,
};

fn graph_format(width: W) -> MachineIntegerType {
    match width {
        W::Bits8 => MachineIntegerType::UInt8,
        W::Bits16 => MachineIntegerType::UInt16,
        W::Bits32 => MachineIntegerType::Int32,
        W::Bits64 => MachineIntegerType::UInt64,
        W::Bits128 => MachineIntegerType::UInt128,
    }
}

/// Follow operators on the graph work stack. Retained folds, matches and
/// choices remain opaque at the boundary where an atom was supplied.
fn graph_producer(term: &KernelTerm) -> Option<&KernelTerm> {
    use crate::kernel::primitives::WrittenWordSlot as Slot;
    match term.node() {
        N::MachineObservationInput { observation, .. } => Some(observation.written_producer()),
        N::WrittenMachine(_) => match term.node().written_word_slot()? {
            Slot::Produced(producer) => Some(producer.operand_root()),
            slot @ Slot::Leaf(..) => slot.syntax_root(),
            _ => None,
        },
        _ => None,
    }
}

impl TermClasses {
    /// The direct registrar and the consequences of conversion laws use
    /// the same operation. Signedness affects division, remainder and right
    /// shift. The other operations read only bits. Their separate source
    /// obligations are checked before registration.
    pub(super) fn intern_binary_operation(
        &mut self,
        format: MachineIntegerType,
        operator: MachineBinaryOp,
        width: W,
        a: u64,
        b: u64,
    ) -> u64 {
        use MachineBinaryOp::*;
        let format = match operator {
            Divide | Remainder | ShiftRight => format,
            Add | Subtract | Multiply | ShiftLeft | BitwiseAnd | BitwiseOr | BitwiseXor => {
                graph_format(width)
            }
        };
        let node = if width == W::Bits32 {
            match (format, operator) {
                (_, MachineBinaryOp::Add) => Node::App(Application::Int32Add(a, b)),
                (_, MachineBinaryOp::BitwiseXor) => {
                    Node::App(Application::Int32Binary(Int32Binary::BitwiseXor, a, b))
                }
                (MachineIntegerType::UInt32, MachineBinaryOp::Divide) => {
                    Node::App(Application::Int32Binary(Int32Binary::UnsignedDivide, a, b))
                }
                (MachineIntegerType::UInt32, MachineBinaryOp::Remainder) => Node::App(
                    Application::Int32Binary(Int32Binary::UnsignedRemainder, a, b),
                ),
                _ => Node::App(Application::Int32Binary(
                    Int32Binary::other(format, operator),
                    a,
                    b,
                )),
            }
        } else if format == MachineIntegerType::UInt64 && !operator.is_shift() {
            let op = match operator {
                MachineBinaryOp::Add => UInt64Binary::Add,
                MachineBinaryOp::Subtract => UInt64Binary::Subtract,
                MachineBinaryOp::Multiply => UInt64Binary::Multiply,
                MachineBinaryOp::Divide => UInt64Binary::Divide,
                MachineBinaryOp::Remainder => UInt64Binary::Remainder,
                MachineBinaryOp::BitwiseAnd => UInt64Binary::And,
                MachineBinaryOp::BitwiseOr => UInt64Binary::Or,
                MachineBinaryOp::BitwiseXor => UInt64Binary::Xor,
                _ => unreachable!("non-shift operator"),
            };
            Node::App(Application::UInt64Binary(op, a, b))
        } else {
            let head = self.intern_node(Node::MachineBinary(B::Machine(format, operator), width));
            let partial = self.apply(head, a);
            Node::App(Application::Apply(partial, b))
        };
        self.intern_node(node)
    }
    pub(super) fn intern_machine_operand(
        &mut self,
        operand: crate::kernel::MachineOperandView<'_>,
        width: W,
    ) -> u64 {
        let crate::kernel::MachineOperandView::Shared(root) = operand;
        self.intern_shared_machine(root, width)
    }

    fn intern_opaque_shared_machine(&mut self, term: &KernelTerm, width: W) -> u64 {
        let format = graph_format(width);
        let atom = if let N::Variable(name) = term.node() {
            // Variable graph nodes are keyed by declaration and carrier width.
            let root = KernelTerm::variable(
                crate::kernel::KernelType::Program(format.program_type()),
                *name,
            );
            MachineAtom(
                crate::kernel::SharedMachineIntegerTerm::from_shared(format, root)
                    .expect("machine variable"),
            )
        } else if let N::MachineLiteral(_) = term.node() {
            // Word equality forgets the signedness of 32-bit constants.
            // A narrow slot observes only the low bits of a narrow literal.
            let (spelling, bits) = crate::kernel::MachineOperandView::Shared(term)
                .written_literal_bits()
                .expect("machine literal");
            if (width == W::Bits32 && spelling == MachineIntegerType::UInt32)
                || (matches!(width, W::Bits8 | W::Bits16)
                    && matches!(spelling.bits(), 8 | 16 | 128))
            {
                MachineAtom::literal(format, bits & format.mask())
            } else {
                MachineAtom(
                    crate::kernel::SharedMachineIntegerTerm::from_shared(
                        format,
                        term.with_machine_observation_type(format),
                    )
                    .expect("literal observation"),
                )
            }
        } else if let N::IntegerAddress { address, .. } = term.node() {
            if width == W::Bits64 {
                return self.numeric_address(address.written().expect("integer address"));
            }
            MachineAtom(
                crate::kernel::SharedMachineIntegerTerm::from_selected_address_root(format, term)
                    .expect("address observation"),
            )
        } else {
            MachineAtom::from_numeric_operand(
                format,
                crate::kernel::MachineOperandView::Shared(term),
            )
        };
        self.intern_machine_atom(width, atom)
    }

    fn intern_machine_atom(&mut self, width: W, atom: MachineAtom) -> u64 {
        self.intern_node(Node::Bits(width, atom))
    }

    // Exact-cell selection already chose and recorded the version. Reopening the
    // read as a general expression would run comparison-point selection again.
    pub(super) fn intern_selected_read(&mut self, read: &crate::kernel::WrittenMachineRead) -> u64 {
        let width = W::of_load(read.kind());
        if read.kind() == super::reads::word64_kind() {
            return self.intern_uint64_read(read.point(), read.address());
        }
        let atom = MachineAtom(
            crate::kernel::SharedMachineIntegerTerm::registered_read_observation(
                graph_format(width),
                read,
            ),
        );
        self.intern_machine_atom(width, atom)
    }

    fn intern_shared_read(&mut self, term: &KernelTerm, width: W) -> u64 {
        use crate::kernel::MachineOperandView;
        let selected = crate::kernel::equality_graph::retained_comparison_read(term)
            .unwrap_or_else(|| term.clone());
        // Only a complete 64-bit load participates in pointer congruence.
        // A narrow read observed at 64 bits keeps its own typed identity.
        if width == W::Bits64
            && let Some((point, address, _)) = crate::kernel::equality_graph::graph_word_read_parts(
                width,
                MachineOperandView::Shared(&selected),
            )
        {
            return self.intern_uint64_read(point, address);
        }
        if matches!(selected.node(), N::MemoryLoad { .. }) {
            self.intern_opaque_shared_machine(&selected, width)
        } else {
            // Canonicalization can expose the stored producer.
            self.intern_shared_machine(&selected, width)
        }
    }

    pub(super) fn remember_shared_machine(&mut self, root: &KernelTerm, width: W, class: u64) {
        if width == W::Bits32
            && let Some((_, slots)) = root.node().written_word_slots()
            && slots
                .iter()
                .any(|slot| matches!(slot, crate::kernel::WrittenWordSlot::Call(_)))
            && let Some(call) = crate::kernel::SharedMachineIntegerTerm::from_selected_word_call(
                MachineIntegerType::Int32,
                root,
            )
        {
            let key = MachineAtom(call);
            if let Some(previous) = self.nested_word_classes.get(&key).copied() {
                self.join(MergeRule::WordIdentity, (class, previous));
            } else {
                self.nested_word_classes.insert(key, class);
            }
        }
        self.shared_machine_classes
            .insert((root.id(), width), (root.clone(), class));
    }

    pub(super) fn intern_shared_machine(&mut self, term: &KernelTerm, width: W) -> u64 {
        // Each child carries the width at which its parent reads it. A
        // chain of casts or narrow shifts stays on this worklist even when
        // it alternates widths.
        let mut pending = vec![(term, width, false)];
        while let Some((term, width, finish)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let key = (term.id(), width);
            if self.shared_machine_classes.contains_key(&key) {
                continue;
            }
            // The observation may read an operator at another carrier width.
            // Legacy registration keeps such an operator opaque (except for
            // its explicit add/sub cancellation). Use the native numeric observation identity
            // without exporting the operator's shared descendants.
            let operator_format = match term.node() {
                N::MachineBinary { format, .. } | N::MachineUnary { format, .. } => Some(*format),
                _ => None,
            };
            if operator_format.is_some_and(|format| {
                let native = W::native(format);
                native != width
                    && !matches!(
                        (term.node(), width),
                        (
                            N::MachineUnary {
                                format: MachineIntegerType::UInt32,
                                ..
                            },
                            W::Bits64
                        )
                    )
            }) {
                let cancellation = match term.node() {
                    N::MachineBinary {
                        format,
                        operator,
                        arguments: [left, right],
                    } if matches!(format.bits(), 32 | 64) => match left.node() {
                        N::MachineBinary {
                            format: inner_format,
                            operator: inner_op,
                            arguments: [base, added],
                        } if format == inner_format
                            && matches!(
                                (operator, inner_op),
                                (MachineBinaryOp::Add, MachineBinaryOp::Subtract)
                                    | (MachineBinaryOp::Subtract, MachineBinaryOp::Add)
                            )
                            && matches!(
                                added.node(),
                                N::MachineLiteral(
                                    L::Word32(_) | L::UInt32(_) | L::Int64(_) | L::UInt64(_)
                                )
                            )
                            && added == right =>
                        {
                            Some(base)
                        }
                        _ => None,
                    },
                    _ => None,
                };
                let class = if let Some(base) = cancellation {
                    if !finish {
                        pending.push((term, width, true));
                        pending.push((base, width, false));
                        continue;
                    }
                    self.shared_machine_classes
                        .get(&(base.id(), width))
                        .unwrap()
                        .1
                } else {
                    self.intern_opaque_shared_machine(term, width)
                };
                self.shared_machine_classes
                    .insert(key, (term.clone(), class));
                continue;
            }
            let class = match term.node() {
                N::Fold(_) | N::Match(_)
                    if matches!(term.ty(), crate::kernel::KernelType::Program(ty)
                        if super::congruence::scopes::scalar_width(*ty) == Some(width)) =>
                {
                    self.intern_binder(term)
                }
                N::FloatConvert {
                    source,
                    destination,
                    operand,
                } if let Some(format) = MachineIntegerType::from_program_type(*destination)
                    && W::native(format) == width =>
                {
                    let head = self.intern_node(Node::Float(
                        super::congruence::FloatHead::Convert(*source, *destination),
                    ));
                    let input = self.intern_float(operand);
                    self.apply(head, input)
                }
                N::ThreadHandle(_) | N::Fold(_) | N::Match(_) | N::FloatConvert { .. } => {
                    self.intern_opaque_shared_machine(term, width)
                }
                N::MachineWordCall { .. } | N::Call { .. } => self.intern_machine_call(term, width),
                N::MachineBinary {
                    format,
                    operator,
                    arguments: [left, right],
                } => {
                    // Shift counts are independently promoted. Keep the count's
                    // own carrier so aliases propagate without equating a word
                    // with its truncation or synthesizing a cast.
                    let right_width = if operator.is_shift() {
                        W::of_machine_type(
                            crate::kernel::MachineOperandView::Shared(right)
                                .binary_right_format(*operator, *format),
                        )
                    } else {
                        width
                    };
                    if !finish {
                        pending.push((term, width, true));
                        pending.push((right, right_width, false));
                        pending.push((left, width, false));
                        continue;
                    }
                    let a = self
                        .shared_machine_classes
                        .get(&(left.id(), width))
                        .unwrap()
                        .1;
                    let b = self
                        .shared_machine_classes
                        .get(&(right.id(), right_width))
                        .unwrap()
                        .1;
                    // Reuse the selected operands' current classes. Keeping
                    // old alias IDs here would create a fresh congruent node
                    // for every `(x + 0) + 0` prefix and repeatedly merge the
                    // growing class's parent uses.
                    let (a, b) = if width == W::Bits32 {
                        (self.root(a), self.root(b))
                    } else {
                        (a, b)
                    };
                    let class = self.intern_binary_operation(*format, *operator, width, a, b);
                    // Preserve the literal word identities of the legacy
                    // registration path, solely as graph equalities.
                    let number = |t: &KernelTerm, n| {
                        matches!(t.node(),
                        N::MachineLiteral(L::Int64(v)) if *v == n)
                            || matches!(t.node(), N::MachineLiteral(L::UInt64(v)) if *v == n as u64)
                    };
                    let equivalent = if width == W::Bits64
                        && matches!(
                            format,
                            MachineIntegerType::Int64 | MachineIntegerType::UInt64
                        ) {
                        match operator {
                            MachineBinaryOp::Add if number(left, 0) => Some(b),
                            MachineBinaryOp::Add | MachineBinaryOp::Subtract
                                if number(right, 0) =>
                            {
                                Some(a)
                            }
                            MachineBinaryOp::Multiply if number(left, 0) || number(right, 1) => {
                                Some(a)
                            }
                            MachineBinaryOp::Multiply if number(right, 0) || number(left, 1) => {
                                Some(b)
                            }
                            MachineBinaryOp::Subtract if left == right => {
                                let zero = KernelTerm::machine_word(*format, 0);
                                Some(self.intern_opaque_shared_machine(&zero, width))
                            }
                            // A C count can widen to int64 where a uintn law
                            // uses uint64. For the same valid literal, relate
                            // just the two shifts. The counts keep their own
                            // types, classes and definedness obligations.
                            MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight
                                if *format == MachineIntegerType::UInt64
                                    && right_width == W::Bits64 =>
                            {
                                if let N::MachineLiteral(L::Int64(n @ 0..=63)) = right.node() {
                                    let count =
                                        self.intern_node(Node::literal(*format, *n as u128));
                                    Some(self.intern_binary_operation(
                                        *format, *operator, width, a, count,
                                    ))
                                } else {
                                    None
                                }
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(other) = equivalent {
                        self.join(MergeRule::WordIdentity, (class, other));
                    }
                    if let N::MachineBinary {
                        format: inner_format,
                        operator: inner_op,
                        arguments: [base, added],
                    } = left.node()
                        && matches!(format.bits(), 32 | 64)
                        && format == inner_format
                        && matches!(
                            (operator, inner_op),
                            (MachineBinaryOp::Add, MachineBinaryOp::Subtract)
                                | (MachineBinaryOp::Subtract, MachineBinaryOp::Add)
                        )
                        && matches!(
                            added.node(),
                            N::MachineLiteral(
                                L::Word32(_) | L::UInt32(_) | L::Int64(_) | L::UInt64(_)
                            )
                        )
                        && added == right
                    {
                        let other = self
                            .shared_machine_classes
                            .get(&(base.id(), width))
                            .unwrap()
                            .1;
                        self.join(MergeRule::WordIdentity, (class, other));
                    }
                    class
                }
                N::MachineUnary {
                    format,
                    operator,
                    operand,
                } => {
                    let source_width = W::of_machine_type(*format);
                    if !finish {
                        pending.push((term, width, true));
                        pending.push((operand, source_width, false));
                        continue;
                    }
                    let value = self
                        .shared_machine_classes
                        .get(&(operand.id(), source_width))
                        .expect("registered operand")
                        .1;
                    if width == W::Bits32 {
                        self.intern_application(Application::Int32Unary(Int32Unary::Not, value))
                    } else {
                        let head = self.intern_node(Node::MachineUnary(
                            crate::kernel::BitvectorUnaryOp::Machine(*format, *operator),
                            width,
                        ));
                        self.apply(head, value)
                    }
                }
                N::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => {
                    use MachineCastSpelling::Generic;
                    let generic = *encoding == Generic;
                    let native = W::of_machine_type(*destination);
                    let narrow = generic
                        && width == native
                        && destination.bits() < 32
                        && source.bits() <= 64;
                    let word = generic
                        && width == W::Bits32
                        && source.bits() <= 32
                        && destination.bits() <= 32;
                    if narrow || word || width == native {
                        let source_width = W::of_machine_type(*source);
                        if !finish {
                            pending.push((term, width, true));
                            pending.push((operand, source_width, false));
                            continue;
                        }
                        let value = self
                            .shared_machine_classes
                            .get(&(operand.id(), source_width))
                            .expect("registered operand")
                            .1;
                        let inverse = generic
                            && super::constants::has_byte_load_inverse(
                                *source,
                                *destination,
                                crate::kernel::MachineOperandView::Shared(operand),
                            );
                        if narrow {
                            self.narrow_cast_node(*source, *destination, value, inverse)
                        } else if word {
                            let op = Int32Unary::Cast(*source, *destination);
                            let node = self.intern_application(Application::Int32Unary(op, value));
                            if inverse {
                                self.register_byte_inverse(node, value);
                            }
                            node
                        } else {
                            let head = self.intern_node(Node::MachineUnary(
                                encoding.unary(*source, *destination),
                                width,
                            ));
                            self.apply(head, value)
                        }
                    } else {
                        self.intern_opaque_shared_machine(term, width)
                    }
                }
                N::If {
                    arguments: [guard, yes, no],
                } => {
                    if !finish {
                        pending.push((term, width, true));
                        pending.push((no, width, false));
                        pending.push((yes, width, false));
                        continue;
                    }
                    let a = self
                        .shared_machine_classes
                        .get(&(yes.id(), width))
                        .unwrap()
                        .1;
                    let b = self
                        .shared_machine_classes
                        .get(&(no.id(), width))
                        .unwrap()
                        .1;
                    let head =
                        self.choice_head(super::congruence::ResultSort::Machine(width), guard);
                    let yes = self.apply(head, a);
                    self.apply(yes, b)
                }
                // Leaves retain load-name registration and literal normalization.
                N::MemoryLoad { .. } => self.intern_shared_read(term, width),
                N::IntegerToMachine {
                    destination,
                    operand,
                } if width == W::of_machine_type(*destination)
                    && let N::MachineObservation {
                        format,
                        operand: word,
                    } = operand.node()
                    && destination == format
                    && word.is_shared_machine_operand() =>
                {
                    // Register the written observation and conversion, using
                    // the same restricted round-trip rule as the native path.
                    if !finish {
                        pending.push((term, width, true));
                        pending.push((word, width, false));
                        continue;
                    }
                    let word = self
                        .shared_machine_classes
                        .get(&(word.id(), width))
                        .expect("registered round-trip operand")
                        .1;
                    self.intern_observation_round_trip(*destination, word)
                }
                N::IntegerToMachine { destination, .. }
                    if width == W::of_machine_type(*destination) =>
                {
                    let (_, value) = crate::kernel::MachineOperandView::Shared(term)
                        .stored_integer_conversion()
                        .expect("Integer conversion");
                    if let Some(source) = value.root().exact_shared_integer_observation()
                        && source.ty() == *destination
                    {
                        let word = self.intern_shared_machine(source.producer(), width);
                        self.intern_observation_round_trip(*destination, word)
                    } else {
                        let head = self.intern_node(Node::IntegerToMachine(*destination));
                        let integer = self.intern_shared_integer(&value);
                        self.apply(head, integer)
                    }
                }
                N::BoolCast { .. } => {
                    let (destination, guard) = crate::kernel::MachineOperandView::Shared(term)
                        .boolean_conversion()
                        .expect("Boolean conversion");
                    self.intern_bool_cast(destination, &guard, width)
                        .unwrap_or_else(|| self.intern_opaque_shared_machine(term, width))
                }
                N::IntegerToMachine { .. } => self.intern_opaque_shared_machine(term, width),
                N::ApplicationCount(count) if width == W::Bits64 => {
                    self.pure_application_count(&count.application)
                }
                node if node.written_word_slots().is_some() => {
                    self.intern_machine_call(term, width)
                }
                node if let Some(slot) = node.written_word_slot()
                    && slot.is_float_expression() =>
                {
                    // Keep the float expression opaque at the width of this query.
                    // A bit observation does not perform a numeric conversion.
                    let format = graph_format(width);
                    let operand = crate::kernel::SharedMachineIntegerTerm::from_shared(
                        format,
                        slot.opened(format),
                    )
                    .expect("floating operation in a machine slot");
                    self.intern_machine_atom(width, MachineAtom(operand))
                }
                N::WrittenMachine(_)
                    if let Some(crate::kernel::WrittenWordSlot::IntegerConversion(
                        value,
                        destination,
                        _,
                    )) = term.node().written_word_slot()
                        && width == W::of_machine_type(*destination) =>
                {
                    if let crate::kernel::IntegerNode::Machine(source) = value.node()
                        && source.ty() == *destination
                    {
                        let word = self.intern_shared_machine(source.arithmetic_root(), width);
                        self.intern_observation_round_trip(*destination, word)
                    } else {
                        let head = self.intern_node(Node::IntegerToMachine(*destination));
                        let integer = self.intern_shared_integer(value);
                        self.apply(head, integer)
                    }
                }
                N::MachineObservationInput { .. } | N::WrittenMachine(_)
                    if let Some(producer) = graph_producer(term) =>
                {
                    if producer.is_shared_machine_operand() {
                        if !finish {
                            pending.push((term, width, true));
                            pending.push((producer, width, false));
                            continue;
                        }
                        self.shared_machine_classes
                            .get(&(producer.id(), width))
                            .expect("registered producer")
                            .1
                    } else {
                        let root = super::super::machine_inputs::retained_graph_root(producer);
                        self.intern_shared_machine(&root, width)
                    }
                }
                N::WrittenMachine(_) => {
                    use crate::kernel::primitives::WrittenWordSlot as Slot;
                    match term.node().written_word_slot() {
                        Some(Slot::MixedCall(_)) => self.intern_machine_call(term, width),
                        Some(Slot::Read(read, _))
                            if width == W::Bits64
                                && Some(read.kind())
                                    == crate::kernel::LoadKind::of_type(
                                        crate::kernel::ProgramType::UInt64,
                                    ) =>
                        {
                            self.intern_uint64_read(read.point(), read.address())
                        }
                        Some(Slot::BoolCast(destination, guard, _))
                            if let Some(class) =
                                self.intern_bool_cast(*destination, guard, width) =>
                        {
                            class
                        }
                        _ => {
                            let atom =
                                crate::kernel::SharedMachineIntegerTerm::from_retained_input(
                                    graph_format(width),
                                    term,
                                )
                                .expect("retained graph atom");
                            self.intern_machine_atom(width, MachineAtom(atom))
                        }
                    }
                }
                N::Variable(variable)
                    if crate::kernel::is_load_variable(variable)
                        && let Some(read) = crate::kernel::eval::registered_scalar_read_term(
                            variable,
                            graph_format(width),
                        ) =>
                {
                    if width == W::Bits64
                        && let Some((point, address)) =
                            uint64_read(crate::kernel::MachineOperandView::Shared(term))
                    {
                        self.intern_uint64_read(&point, &address)
                    } else {
                        self.intern_opaque_shared_machine(&read, width)
                    }
                }
                N::Variable(_)
                | N::MachineLiteral(_)
                | N::ApplicationCount(_)
                | N::IntegerAddress { .. } => self.intern_opaque_shared_machine(term, width),
                _ => unreachable!("cached shared native fragment"),
            };
            if width == W::Bits32 && matches!(term.node(), N::If { .. }) {
                self.register_scalar_witness_view(
                    crate::kernel::MachineOperandView::Shared(term),
                    class,
                );
            }
            self.remember_shared_machine(term, width, class);
        }
        self.shared_machine_classes
            .get(&(term.id(), width))
            .unwrap()
            .1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{IntegerTerm, KernelTermImport, SharedMachineIntegerTerm};

    #[test]
    fn only_equal_in_range_literal_counts_link_the_two_unsigned_shifts() {
        use crate::kernel::{MachineOperandView as V, test_terms::machine_variable};
        use MachineBinaryOp::{ShiftLeft, ShiftRight};
        use MachineIntegerType::{Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let value = machine_variable(UInt64, Variable(982053));
        let other = machine_variable(UInt64, Variable(982054));
        let shift = |op, x: &KernelTerm, ty, count| {
            KernelTerm::machine_binary_shared(
                UInt64,
                op,
                [x.clone(), KernelTerm::machine_word(ty, count)],
            )
        };
        for (op, different) in [(ShiftLeft, ShiftRight), (ShiftRight, ShiftLeft)] {
            for n in [0, 1, 31, 59, 63, 64, u128::from(u64::MAX)] {
                let signed = shift(op, &value, Int64, n);
                let unsigned = shift(op, &value, UInt64, n);
                for pair in [[&signed, &unsigned], [&unsigned, &signed]] {
                    let mut classes = TermClasses::default();
                    let [a, b] = classes.machine_classes(W::Bits64, pair.map(V::Shared));
                    assert_eq!(classes.root(a) == classes.root(b), n < 64, "{op:?} {n}");
                    for unrelated in [
                        shift(op, &value, UInt64, n ^ 1),
                        shift(op, &other, UInt64, n),
                        shift(different, &value, UInt64, n.max(1)),
                    ] {
                        let node = classes.intern_shared_machine(&unrelated, W::Bits64);
                        assert_ne!(classes.root(a), classes.root(node));
                    }
                }
            }
        }
    }

    #[test]
    fn registering_scalar_reads_keeps_points_addresses_and_widths_without_opening_words() {
        use crate::kernel::{
            AddressBase, AddressOffset, KernelMemoryRead, KernelTermExport, LoadKind,
            SymbolicMemory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let second = ProgramPoint::starting_at(&memory).for_exact_read();
        let mut classes = TermClasses::default();
        for (format, kind) in [
            (MachineIntegerType::UInt8, LoadKind::UInt8),
            (MachineIntegerType::Int16, LoadKind::Int16),
            (MachineIntegerType::Int32, LoadKind::Int32),
            (MachineIntegerType::UInt64, LoadKind::Bits64),
        ] {
            let read = |point: &ProgramPoint, address: &Address| {
                KernelMemoryRead::at(point.clone(), address).scalar_operand(format, kind)
            };
            let root = read(&first, &cell);
            let sibling = read(&first, &cell.offset_by_bytes(8));
            let later = read(&second, &cell);
            let width = W::of_machine_type(format);
            let exports = KernelTermExport::machine_export_count();
            let id = classes.intern_shared_machine(&root, width);
            assert_eq!(id, classes.intern_shared_machine(&root, width));
            let selected = crate::kernel::eval::comparison_cell_of_exact_read(&first, &cell, kind)
                .written_read(kind);
            assert_eq!(id, classes.intern_selected_read(&selected), "{kind:?}");
            use crate::kernel::WrittenWordSlot;
            let retained = KernelTerm::from_written_word_slot(
                format,
                WrittenWordSlot::Read(selected, Default::default()),
            );
            assert_eq!(
                id,
                classes.intern_shared_machine(&retained, width),
                "{kind:?}"
            );
            assert!(matches!(retained.node().written_word_slot(),
                Some(WrittenWordSlot::Read(_, output)) if output.get().is_none()));
            assert_ne!(id, classes.intern_shared_machine(&sibling, width));
            assert_ne!(id, classes.intern_shared_machine(&later, width));
            if width != W::Bits64 {
                assert_ne!(id, classes.intern_shared_machine(&root, W::Bits64));
            }
            assert!(
                [root, sibling, later]
                    .iter()
                    .all(|term| !term.has_cached_machine_leaf())
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    const WIDTHS: [W; 5] = [W::Bits8, W::Bits16, W::Bits32, W::Bits64, W::Bits128];

    fn opaque_class(classes: &mut TermClasses, root: &KernelTerm, width: W) -> u64 {
        let observed = graph_format(width);
        let atom = SharedMachineIntegerTerm::from_shared(
            observed,
            root.with_machine_observation_type(observed),
        )
        .unwrap();
        classes.intern_machine_atom(width, MachineAtom(atom))
    }

    #[test]
    fn integer_conversions_are_applications_only_at_the_declared_width() {
        use crate::kernel::{KernelTermExport, KernelType, WrittenWordSlot};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(1_006_651);
        for destination in crate::kernel::machine_integer::FORMATS {
            let root = KernelTerm::integer_to_machine(
                destination,
                KernelTerm::variable(KernelType::Integer, variable),
            )
            .unwrap();
            let slot = KernelTerm::from_written_word_slot(
                destination,
                WrittenWordSlot::IntegerConversion(
                    IntegerTerm::var(variable).into(),
                    destination,
                    Default::default(),
                ),
            );
            for width in WIDTHS {
                let mut classes = TermClasses::default();
                let exports = KernelTermExport::integer_export_count();
                let actual = classes.intern_shared_machine(&root, width);
                let expected = if width == W::of_machine_type(destination) {
                    let retained = classes.intern_shared_machine(&slot, width);
                    assert_eq!(classes.root(retained), classes.root(actual));
                    let head = classes.intern_node(Node::IntegerToMachine(destination));
                    let operand = classes.intern_integer(&IntegerTerm::var(variable));
                    classes.apply(head, operand)
                } else {
                    opaque_class(&mut classes, &root, width)
                };
                assert_eq!(
                    classes.root(actual),
                    classes.root(expected),
                    "{destination:?} at {width:?}"
                );
                assert!(!root.has_cached_machine_leaf());
                assert!(matches!(slot.node().written_word_slot(),
                    Some(WrittenWordSlot::IntegerConversion(_, _, output)) if output.get().is_none()));
                assert_eq!(KernelTermExport::integer_export_count(), exports);
            }
        }
    }

    #[test]
    fn float_conversions_are_typed_applications_only_at_the_declared_width() {
        use crate::kernel::{KernelTermExport, KernelType, ProgramType};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            let root = KernelTerm::numeric_float_convert(
                format.program_type(),
                ProgramType::Float32,
                KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999974)),
            )
            .unwrap();
            for width in WIDTHS {
                let mut classes = TermClasses::default();
                let exports = KernelTermExport::machine_export_count();
                let actual = classes.intern_shared_machine(&root, width);
                let expected = opaque_class(&mut classes, &root, width);
                assert_eq!(
                    classes.root(actual) == classes.root(expected),
                    width != W::native(format),
                    "{format:?} {width:?}"
                );
                assert!(!root.has_cached_machine_leaf());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn boolean_casts_keep_the_guard_and_destination_at_the_declared_width() {
        use crate::kernel::{KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(999461);
        for format in crate::kernel::machine_integer::FORMATS {
            let slot = KernelTerm::from_written_word_slot(
                format,
                crate::kernel::WrittenWordSlot::BoolCast(
                    format,
                    crate::kernel::StoredConditionTerm::variable(variable),
                    Default::default(),
                ),
            );
            let root =
                KernelTerm::bool_cast(format, KernelTerm::variable(KernelType::Bool, variable))
                    .unwrap();
            assert!(matches!(root.node(), N::BoolCast { .. }));
            for width in WIDTHS {
                let mut classes = TermClasses::default();
                let exports = KernelTermExport::machine_export_count();
                let actual = classes.intern_shared_machine(&root, width);
                let retained = classes.intern_shared_machine(&slot, width);
                let expected = if width == W::of_machine_type(format) {
                    let head = classes.intern_node(Node::BoolCast(format));
                    let operand = classes.intern_node(Node::BoolVariable(variable));
                    classes.apply(head, operand)
                } else {
                    opaque_class(&mut classes, &root, width)
                };
                assert_eq!(classes.root(actual), classes.root(retained));
                assert_eq!(
                    classes.root(actual),
                    classes.root(expected),
                    "{format:?} {width:?}"
                );
                assert!(!root.has_cached_machine_leaf());
                assert!(!slot.node().written_boolean_cast_has_native_output());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn boolean_call_casts_follow_argument_classes_without_exporting_the_calls() {
        use crate::kernel::{PureFunctionArgument, StoredConditionTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let mut classes = TermClasses::default();
        let mut register = |argument: &KernelTerm| {
            let arguments = vec![PureFunctionArgument::from(
                crate::kernel::test_terms::int32_value(argument),
            )];
            let application = crate::kernel::SharedPureApplication::intern_fixture(
                "graph_predicate".into(),
                arguments,
            );
            let root = KernelTermImport::default().boolean_call(&application);
            let to = MachineIntegerType::Int32;
            let cast = KernelTerm::bool_cast(to, root).unwrap();
            let shared = classes.intern_shared_machine(&cast, W::Bits32);
            let guard = StoredConditionTerm::from_written_call(&application);
            let retained = classes.intern_bool_cast(to, &guard, W::Bits32).unwrap();
            assert_eq!(shared, retained);
            assert!(!cast.has_cached_machine_leaf());
            assert!(!application.has_native_call_output());
            assert!(!application.has_written_scalar_argument_output(0));
            shared
        };
        let x = crate::kernel::test_terms::int32_variable(995851);
        let y = crate::kernel::test_terms::int32_variable(995852);
        let left = register(&x);
        let right = register(&y);
        assert_ne!(classes.root(left), classes.root(right));
        classes.add_machine_equality(
            W::Bits32,
            [&x, &y].map(crate::kernel::MachineOperandView::Shared),
        );
        assert_eq!(classes.root(left), classes.root(right));
    }

    #[test]
    fn graph_address_identity_keeps_the_pointer_and_carrier_width() {
        use crate::kernel::{Address, KernelTermExport};
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(999460));
        let sibling = address.offset_by_bytes(8);
        let [signed, unsigned] = [MachineIntegerType::Int64, MachineIntegerType::UInt64]
            .map(|format| KernelTerm::rewritten_integer_address(format, &address, None));
        let other =
            KernelTerm::rewritten_integer_address(MachineIntegerType::UInt64, &sibling, None);
        let mut classes = TermClasses::default();
        let exports = KernelTermExport::machine_export_count();
        let numeric = classes.numeric_address(&address);
        let mut keys = std::collections::BTreeSet::new();
        for width in [W::Bits8, W::Bits16, W::Bits32, W::Bits64, W::Bits128] {
            let [a, b, c] =
                [&signed, &unsigned, &other].map(|term| classes.intern_shared_machine(term, width));
            assert_eq!(classes.root(a), classes.root(b), "{width:?}");
            assert_ne!(classes.root(a), classes.root(c), "{width:?}");
            assert_eq!(classes.root(a) == classes.root(numeric), width == W::Bits64);
            assert!(keys.insert(classes.root(a)));
        }
        for root in [&signed, &unsigned, &other] {
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn graph_literals_join_only_at_their_observed_width() {
        use crate::kernel::{KernelTermExport, MachineIntegerType as Ty};
        let _session = crate::kernel::VerificationSession::enter();
        let mut classes = TermClasses::default();
        let exports = KernelTermExport::machine_export_count();
        for (format, canonical, width, bits) in [
            (Ty::UInt32, Ty::Int32, W::Bits32, u32::MAX as u128),
            (Ty::Int16, Ty::UInt16, W::Bits16, 0xffff),
            (Ty::Int8, Ty::UInt8, W::Bits8, 0xff),
            (Ty::UInt128, Ty::UInt8, W::Bits8, 0x1ff),
        ] {
            let source = KernelTerm::machine_word(format, bits);
            let reduced = KernelTerm::machine_word(canonical, bits & canonical.mask());
            let other = KernelTerm::machine_word(canonical, 0);
            let a = classes.intern_shared_machine(&source, width);
            use crate::kernel::WrittenWordSlot;
            let retained = KernelTerm::from_written_word_slot(
                format,
                WrittenWordSlot::rewritten_argument(source.clone()).unwrap(),
            );
            assert_eq!(a, classes.intern_shared_machine(&retained, width));
            assert!(matches!(retained.node().written_word_slot(),
                Some(WrittenWordSlot::Leaf(_, output)) if output.get().is_none()));
            let b = classes.intern_shared_machine(&reduced, width);
            let c = classes.intern_shared_machine(&other, width);
            assert_eq!(classes.root(a), classes.root(b));
            assert_ne!(classes.root(a), classes.root(c));
            assert!(!source.has_cached_machine_leaf());
            assert!(!reduced.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn common_call_registration_matches_retained_slots_without_output() {
        use crate::kernel::{KernelTermExport, PureFunctionArgument, SharedPureApplication};
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            let application = SharedPureApplication::intern_fixture(
                "registered_call".into(),
                vec![PureFunctionArgument::from(
                    crate::kernel::test_terms::int32_variable_value(995850),
                )],
            );
            let root = KernelTermImport::default().machine_call(format, &application);
            let retained = KernelTerm::from_written_word_slot(
                format,
                crate::kernel::WrittenWordSlot::mixed_call(
                    application.name().into(),
                    application.arguments().iter().cloned(),
                    crate::kernel::DeclaredResultType::int32(),
                ),
            );
            let mut classes = TermClasses::default();
            let width = W::of_machine_type(format);
            let exports = KernelTermExport::machine_export_count();
            let shared = classes.intern_shared_machine(&root, width);
            let written = classes.intern_shared_machine(&retained, width);
            assert!(
                !retained
                    .node()
                    .written_word_mixed_call()
                    .unwrap()
                    .has_native_output()
            );
            assert_eq!(classes.root(shared), classes.root(written), "{format:?}");
            assert_eq!(classes.intern_shared_machine(&root, width), shared);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn captured_machine_call_registration_keeps_the_selected_arguments() {
        use crate::kernel::{
            ExecutionState, LoadKind, PureFunctionArgument, SharedPureApplication,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let read = crate::kernel::WrittenMachineRead::named(
            point.clone(),
            Box::new(crate::kernel::Address::symbolic(Variable(995_872))),
            LoadKind::UInt16,
        );
        let selected = crate::kernel::SharedMachineIntegerTerm::registered_read_observation(
            MachineIntegerType::UInt16,
            &read,
        );
        let (site, address, kind) = selected.operand_view().written_read_point().unwrap();
        assert!(site.written_read_key() == point.written_read_key());
        assert_eq!((&address, kind), (read.address(), LoadKind::UInt16));
        let argument = PureFunctionArgument::from(selected);
        let application = SharedPureApplication::intern_fixture(
            "captured_registration".into(),
            vec![
                argument,
                PureFunctionArgument::Integer(crate::kernel::IntegerTerm::constant_i64(7).into()),
            ],
        );
        let mut classes = TermClasses::default();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let root = KernelTermImport::default().machine_call(format, &application);
            let width = W::of_machine_type(format);
            let captured = classes.intern_captured_machine_call(&application, width);
            let retained = classes.intern_shared_machine(&root, width);
            assert_eq!(classes.root(captured), classes.root(retained));
            assert_eq!(
                root.captured_machine_application().unwrap().payload_id(),
                application.payload_id()
            );
            assert!(!root.has_exported_machine_leaf());
            assert!(!application.has_native_call_output());
        }
    }

    #[test]
    fn every_comparison_preserves_truth_and_late_merges() {
        use crate::kernel::{
            CompareRelation as R, MachineOperandView as V, test_terms::machine_variable,
        };
        for format in crate::kernel::machine_integer::FORMATS {
            for relation in [
                R::Equal,
                R::LessThan,
                R::LessEqual,
                R::GreaterThan,
                R::GreaterEqual,
            ] {
                let _session = crate::kernel::VerificationSession::enter();
                let x = machine_variable(format, Variable(982410));
                let y = machine_variable(format, Variable(982411));
                let sum = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [x.clone(), y.clone()],
                );
                let operands = [&sum, &y].map(V::Shared);
                let mut classes = TermClasses::default();
                let before = classes.machine_comparison_node(format, relation, operands);
                for truth in [false, true] {
                    let mut admitted = TermClasses::default();
                    assert!(admitted.admit_machine_comparison(format, relation, operands, truth));
                    let key =
                        admitted.register_machine_comparison_operands(format, relation, operands);
                    assert!(admitted.lookup_comparison(key, truth));
                    assert!(!admitted.lookup_comparison(key, !truth));
                }

                classes.add_machine_equality(W::of_machine_type(format), [&x, &y].map(V::Shared));
                let again = classes.machine_comparison_node(format, relation, operands);
                assert_eq!(classes.root(before), classes.root(again));
                let doubled = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [y.clone(), y.clone()],
                );
                let replaced = classes.machine_comparison_node(
                    format,
                    relation,
                    [&doubled, &x].map(V::Shared),
                );
                assert_eq!(
                    classes.root(before),
                    classes.root(replaced),
                    "{format:?} {relation:?}"
                );
                assert!(
                    [&x, &y, &sum, &doubled]
                        .iter()
                        .all(|root| !root.has_cached_machine_leaf())
                );
            }
        }
    }

    #[test]
    fn unsized_word_observations_register_their_selected_call_without_output() {
        use crate::kernel::{KernelTermExport, WrittenWordSlot, test_terms};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let observe = |id| {
            let slot = WrittenWordSlot::rewritten_argument(test_terms::int32_variable(id)).unwrap();
            let root = KernelTerm::written_word_call(format, "graph_opaque".into(), [slot]);
            let input = SharedMachineIntegerTerm::from_selected_word_call(format, &root).unwrap();
            assert!(input.shared_operand().is_none());
            input
        };
        let input = observe(1_048_145);
        let other = observe(1_048_146);
        let exports = KernelTermExport::machine_export_count();
        let mut classes = TermClasses::default();
        let first = classes.intern_integer(&IntegerTerm::Machine(input.clone()));
        let repeated = classes.intern_integer(&IntegerTerm::Machine(observe(1_048_145)));
        let distinct = classes.intern_integer(&IntegerTerm::Machine(other.clone()));
        assert_eq!(classes.root(first), classes.root(repeated));
        assert_ne!(classes.root(first), classes.root(distinct));
        for term in [input, other] {
            let leaf = KernelTerm::machine_observation_leaf(format, term.clone());
            let wrapped = classes.intern_shared_machine(&leaf, W::Bits32);
            let direct = classes.intern_shared_machine(term.producer(), W::Bits32);
            assert_eq!(classes.root(wrapped), classes.root(direct));
            assert!(!term.has_boxed_operand());
            assert!(!term.producer().node().written_call_has_native_output());
            let (name, slots) = term.producer().node().written_word_slots().unwrap();
            assert_eq!((name, slots.len()), ("graph_opaque", 1));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn unsized_calls_keep_their_arguments_when_observed_at_a_wider_width() {
        use crate::kernel::{KernelTermExport, WrittenWordSlot, test_terms};
        let _session = crate::kernel::VerificationSession::enter();
        let input = |format, id| {
            KernelTerm::written_word_call(
                format,
                "graph_word_width".into(),
                [WrittenWordSlot::rewritten_argument(test_terms::int32_variable(id)).unwrap()],
            )
        };
        let mut classes = TermClasses::default();
        let exports = KernelTermExport::machine_export_count();
        let source = input(MachineIntegerType::Int32, 1_048_381);
        let other = input(MachineIntegerType::Int32, 1_048_382);
        let narrow = classes.intern_shared_machine(&source, W::Bits32);
        for width in [W::Bits64, W::Bits128] {
            let wide = input(graph_format(width), 1_048_381);
            let a = classes.intern_shared_machine(&source, width);
            let b = classes.intern_shared_machine(&wide, width);
            let c = classes.intern_shared_machine(&other, width);
            assert_eq!(classes.root(a), classes.root(b));
            assert_ne!(classes.root(a), classes.root(c));
            assert_ne!(classes.root(a), classes.root(narrow));
            assert!(!wide.node().written_call_has_native_output());
        }
        assert!(!source.node().written_call_has_native_output());
        assert!(!other.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_registration_preserves_cross_width_opaque_identities() {
        use crate::kernel::{
            MachineIntegerType as M,
            test_terms::{machine_literal, machine_variable},
        };
        for format in crate::kernel::machine_integer::FORMATS {
            let _session = crate::kernel::VerificationSession::enter();
            let variable = machine_variable(format, Variable(982401));
            let literal = machine_literal(
                if format.bits() <= 32 {
                    M::Int32
                } else {
                    M::UInt64
                },
                1,
            );
            let child = KernelTerm::machine_binary_shared(
                M::UInt32,
                MachineBinaryOp::Add,
                [&variable, &literal].map(|root| root.with_machine_observation_type(M::UInt32)),
            )
            .with_machine_observation_type(format);
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::ShiftRight,
            ] {
                for left in [&variable, &child] {
                    let binary = |operator: MachineBinaryOp, base: &KernelTerm| {
                        let right = if operator.is_shift() {
                            literal.clone()
                        } else {
                            literal.with_machine_observation_type(format)
                        };
                        KernelTerm::machine_binary_shared(format, operator, [base.clone(), right])
                    };
                    let term = binary(op, left);
                    let add = binary(MachineBinaryOp::Add, &term);
                    let cancellation = binary(MachineBinaryOp::Subtract, &add);
                    let complement = KernelTerm::machine_unary_shared(
                        format,
                        crate::kernel::MachineUnaryOp::BitwiseNot,
                        term.clone(),
                    );
                    for width in WIDTHS {
                        let mut classes = TermClasses::default();
                        let observed = graph_format(width);
                        let [value, cancelled, inverted] =
                            [&term, &cancellation, &complement].map(|root| {
                                let observation = SharedMachineIntegerTerm::from_shared(
                                    observed,
                                    root.with_machine_observation_type(observed),
                                )
                                .unwrap();
                                let id = classes.intern_shared_machine(
                                    observation.shared_operand().unwrap(),
                                    width,
                                );
                                classes.intern_integer(&IntegerTerm::Machine(observation.clone()));
                                assert!(!observation.has_boxed_operand());
                                let original = classes.intern_shared_machine(root, width);
                                assert_eq!(
                                    classes.root(id),
                                    classes.root(original),
                                    "{format:?} {op:?} at {observed:?}"
                                );
                                id
                            });
                        assert_ne!(classes.root(value), classes.root(inverted));
                        if matches!(format.bits(), 32 | 64) {
                            assert_eq!(classes.root(value), classes.root(cancelled));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn shared_machine_operators_follow_late_merges() {
        use crate::kernel::{
            MachineOperandView as V,
            test_terms::{machine_literal, machine_variable},
        };
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            if format.bits() == 128 {
                continue;
            }
            let width = W::of_machine_type(format);
            let variable = |id| machine_variable(format, Variable(id));
            let constant = |bits| machine_literal(format, bits);
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
                MachineBinaryOp::BitwiseXor,
            ] {
                for right in [variable(981001), constant(0), constant(1)] {
                    let x = variable(981000);
                    let three = constant(3);
                    let root =
                        KernelTerm::machine_binary_shared(format, op, [x.clone(), right.clone()]);
                    let observation =
                        SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                    let mut classes = TermClasses::default();
                    let original = classes.intern_shared_machine(&root, width);
                    classes.intern_integer(&IntegerTerm::Machine(observation.clone()));
                    assert!(!observation.has_boxed_operand());
                    classes.add_machine_equality(width, [&x, &three].map(V::Shared));
                    let replaced = KernelTerm::machine_binary_shared(format, op, [three, right]);
                    let after = classes.intern_shared_machine(&replaced, width);
                    let again = classes.intern_shared_machine(&root, width);
                    assert_eq!(classes.root(original), classes.root(again));
                    assert_eq!(
                        classes.root(after),
                        classes.root(again),
                        "{format:?} {op:?}"
                    );
                    assert!(!root.has_cached_machine_leaf());
                    assert!(!replaced.has_cached_machine_leaf());
                }
            }
        }
    }

    #[test]
    fn generic_casts_follow_source_merges_only_at_transparent_widths() {
        use crate::kernel::{
            MachineOperandView as V, machine_integer::FORMATS, test_terms::machine_variable,
        };
        let _session = crate::kernel::VerificationSession::enter();
        for source in FORMATS {
            for destination in FORMATS {
                let variables = [985101, 985102].map(|id| machine_variable(source, Variable(id)));
                let casts = variables.each_ref().map(|root| {
                    KernelTerm::machine_cast_shared(
                        MachineCastSpelling::Generic,
                        source,
                        destination,
                        root.clone(),
                    )
                });
                for width in WIDTHS {
                    let observed = graph_format(width);
                    let mut classes = TermClasses::default();
                    let [left, right] = casts.each_ref().map(|root| {
                        let observation = SharedMachineIntegerTerm::from_shared(
                            observed,
                            root.with_machine_observation_type(observed),
                        )
                        .unwrap();
                        let value = classes
                            .intern_shared_machine(observation.shared_operand().unwrap(), width);
                        assert!(!observation.has_boxed_operand());
                        value
                    });
                    assert_ne!(classes.root(left), classes.root(right));
                    classes.add_machine_equality(
                        W::of_machine_type(source),
                        variables.each_ref().map(V::Shared),
                    );
                    let transparent = width == W::of_machine_type(destination)
                        || (width == W::Bits32 && source.bits() <= 32 && destination.bits() <= 32);
                    assert_eq!(
                        classes.root(left) == classes.root(right),
                        transparent,
                        "{source:?} -> {destination:?} at {observed:?}",
                    );
                }
            }
        }
    }

    mod scaling_tests {
        include!("../../../scaling_tests/kernel/equality_graph/terms/shared_machine/tests.rs");
    }
}
