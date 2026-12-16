//! Register shared machine operands without exporting boxed prefixes.
//! The operator nodes are the same nodes used by legacy congruence registration.
use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::{
    BitvectorBinaryOp as B, CarrierWidth as W, KernelMachineLiteral as L, KernelTerm,
    KernelTermNode as N,
};

#[cfg(test)]
use crate::kernel::OldMachineTerm as T;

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
    use crate::kernel::primitives::{WrittenCompoundPart as Part, WrittenWordSlot as Slot};
    match term.node() {
        N::MachineObservationInput { observation, .. } => Some(observation.written_producer()),
        N::WrittenMachine(_) => match term.node().written_word_slot()? {
            Slot::Produced(producer) => Some(producer.operand_root()),
            Slot::Compound(compound)
                if matches!(compound.parts().first(), Some(Part::Cast(..))) =>
            {
                Some(compound.argument_root())
            }
            slot @ Slot::Leaf(..) => slot.syntax_root(),
            _ => None,
        },
        _ => None,
    }
}

impl TermClasses {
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
                    && matches!(spelling.format().bits(), 8 | 16 | 128))
            {
                MachineAtom::literal(format, bits & format.format().mask())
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
        self.intern_node(match width {
            W::Bits8 | W::Bits16 => Node::MachineNarrow(atom),
            W::Bits32 => Node::Int32(atom),
            W::Bits64 => Node::UInt64(atom),
            W::Bits128 => Node::Machine128(atom),
        })
    }

    // Exact-cell selection already chose and recorded the version. Reopening the
    // read as a general expression would run comparison-point selection again.
    pub(super) fn intern_selected_read(&mut self, read: &crate::kernel::WrittenMachineRead) -> u64 {
        let width = W::of_load(read.kind());
        if width == W::Bits64
            && Some(read.kind())
                == crate::kernel::LoadKind::of_type(crate::kernel::ProgramType::UInt64)
        {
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

    fn intern_uint64_read(&mut self, point: &ProgramPoint, address: &Address) -> u64 {
        let node = self.uint64_read_node(point, address);
        let id = self.intern_node(node);
        self.enqueue_call_kept_uint64_read(id, point.clone(), address.clone());
        id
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
                let native = if format.format().bits() == 128 {
                    W::Bits64
                } else {
                    W::of_machine_type(format)
                };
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
                    } if matches!(format.format().bits(), 32 | 64) => match left.node() {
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
                N::Match(_) => {
                    let node = self.intern_opaque_shared_machine(term, width);
                    self.queue_constructor_match(
                        node,
                        term.clone(),
                        super::MatchCarrier::Machine(width),
                    );
                    node
                }
                N::ThreadHandle(_)
                | N::Fold(_)
                | N::FloatConvert { .. }
                | N::MachineWordCall { .. } => self.intern_opaque_shared_machine(term, width),
                N::MachineBinary {
                    format,
                    operator,
                    arguments: [left, right],
                } => {
                    // A native narrow left shift's count is a 32-bit word,
                    // as the legacy registration interns it (rule N).
                    let word_count = matches!(width, W::Bits8 | W::Bits16)
                        && *operator == MachineBinaryOp::ShiftLeft;
                    let right_width = if word_count { W::Bits32 } else { width };
                    let opaque_count = width != W::Bits32
                        && format.format().bits() != 128
                        && !word_count
                        && matches!(
                            operator,
                            MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight
                        );
                    if !finish {
                        pending.push((term, width, true));
                        if !opaque_count {
                            pending.push((right, right_width, false));
                        }
                        pending.push((left, width, false));
                        continue;
                    }
                    let a = self
                        .shared_machine_classes
                        .get(&(left.id(), width))
                        .unwrap()
                        .1;
                    let b = if opaque_count {
                        let operand = crate::kernel::SharedMachineIntegerTerm::from_shared(
                            MachineIntegerType::UInt64,
                            right.with_machine_observation_type(MachineIntegerType::UInt64),
                        )
                        .expect("shared count");
                        self.intern_node(Node::OpaqueMachineCount(MachineAtom(operand)))
                    } else {
                        self.shared_machine_classes
                            .get(&(right.id(), right_width))
                            .unwrap()
                            .1
                    };
                    // Reuse the selected operands' current classes. Keeping
                    // old alias IDs here would create a fresh congruent node
                    // for every `(x + 0) + 0` prefix and repeatedly merge the
                    // growing class's parent uses.
                    let (a, b) = if width == W::Bits32 {
                        (self.root(a), self.root(b))
                    } else {
                        (a, b)
                    };
                    let node = if width == W::Bits32 {
                        match (*format, *operator) {
                            (_, MachineBinaryOp::Add) => Node::Int32Add(a, b),
                            (_, MachineBinaryOp::BitwiseXor) => {
                                Node::Int32Binary(Int32Binary::BitwiseXor, a, b)
                            }
                            (MachineIntegerType::UInt32, MachineBinaryOp::Divide) => {
                                Node::Int32Binary(Int32Binary::UnsignedDivide, a, b)
                            }
                            (MachineIntegerType::UInt32, MachineBinaryOp::Remainder) => {
                                Node::Int32Binary(Int32Binary::UnsignedRemainder, a, b)
                            }
                            _ => Node::Int32Binary(Int32Binary::other(*format, *operator), a, b),
                        }
                    } else if *format == MachineIntegerType::UInt64 && !opaque_count {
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
                        Node::UInt64Binary(op, a, b)
                    } else {
                        let head = self.intern_node(Node::MachineBinary(
                            B::Machine(*format, *operator),
                            width,
                        ));
                        let partial = self.intern_node(Node::Apply(head, a));
                        Node::Apply(partial, b)
                    };
                    let class = self.intern_node(node);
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
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(other) = equivalent {
                        self.close(vec![(class, other)]);
                    }
                    if let N::MachineBinary {
                        format: inner_format,
                        operator: inner_op,
                        arguments: [base, added],
                    } = left.node()
                        && matches!(format.format().bits(), 32 | 64)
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
                        self.close(vec![(class, other)]);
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
                        self.intern_node(Node::Int32Unary(Int32Unary::Not, value))
                    } else {
                        let head = self.intern_node(Node::MachineUnary(
                            crate::kernel::BitvectorUnaryOp::Machine(*format, *operator),
                            width,
                        ));
                        self.intern_node(Node::Apply(head, value))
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
                        && destination.format().bits() < 32
                        && source.format().bits() <= 64;
                    let word = generic
                        && width == W::Bits32
                        && source.format().bits() <= 32
                        && destination.format().bits() <= 32;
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
                            let node = self.intern_node(Node::Int32Unary(op, value));
                            if inverse {
                                self.register_byte_inverse(node, value);
                            }
                            node
                        } else {
                            let head = self.intern_node(Node::MachineUnary(
                                encoding.unary(*source, *destination),
                                width,
                            ));
                            self.intern_node(Node::Apply(head, value))
                        }
                    } else {
                        self.intern_opaque_shared_machine(term, width)
                    }
                }
                N::If { .. } => self.intern_opaque_shared_machine(term, width),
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
                    if let crate::kernel::IntegerTerm::Machine(source) = value.as_ref()
                        && source.ty() == *destination
                    {
                        let word = self.intern_shared_machine(&source.producer_root(), width);
                        self.intern_observation_round_trip(*destination, word)
                    } else {
                        let head = self.intern_node(Node::IntegerToMachine(*destination));
                        let integer = self.intern_integer(&value);
                        self.intern_node(Node::Apply(head, integer))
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
                N::Call { .. } if let Some(application) = term.captured_machine_application() => {
                    self.intern_captured_machine_call(application, width)
                }
                N::Call { name, arguments } => {
                    self.intern_retained_machine_call(name, arguments, width)
                }
                node if node.written_word_slots().is_some()
                    && let Some(call) =
                        crate::kernel::SharedMachineIntegerTerm::from_selected_word_call(
                            graph_format(width),
                            term,
                        ) =>
                {
                    self.intern_machine_atom(width, MachineAtom(call))
                }
                node if let Some(slot) = node.written_word_slot()
                    && slot.is_float_arithmetic() =>
                {
                    // Keep float arithmetic opaque at the width of this query.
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
                        self.intern_node(Node::Apply(head, integer))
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
                        Some(Slot::MixedCall(call)) => {
                            let (name, slots) = call.parts();
                            self.intern_written_machine_call(name, slots, width)
                        }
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
                        let node = self.uint64_read_node(&point, &address);
                        let id = self.intern_node(node);
                        self.enqueue_call_kept_uint64_read(id, point, address);
                        id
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
            self.shared_machine_classes
                .insert(key, (term.clone(), class));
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

    #[test]
    fn stored_cast_classes_match_native_at_the_declared_and_observed_widths() {
        use crate::kernel::{KernelTermExport, StoredConditionTerm};
        for destination in crate::kernel::machine_integer::FORMATS {
            for width in [W::Bits8, W::Bits16, W::Bits32, W::Bits64, W::Bits128] {
                let _session = crate::kernel::VerificationSession::enter();
                let variable = Variable(1_006_651);
                for native in [
                    T::BoolCast {
                        to: destination,
                        value: StoredConditionTerm::variable(variable),
                    },
                    T::IntegerToMachine {
                        destination,
                        value: IntegerTerm::var(variable).into(),
                    },
                ] {
                    let root = KernelTermImport::default()
                        .machine_arithmetic(destination, &native)
                        .unwrap();
                    let mut classes = TermClasses::default();
                    let exports = KernelTermExport::integer_export_count();
                    let actual = classes.intern_shared_machine(&root, width);
                    assert_eq!(KernelTermExport::integer_export_count(), exports);
                    assert!(!root.has_cached_machine_leaf());
                    if let T::IntegerToMachine { value, .. } = &native
                        && width == W::of_machine_type(destination)
                    {
                        use crate::kernel::WrittenWordSlot;
                        let slot = KernelTerm::from_written_word_slot(
                            destination,
                            WrittenWordSlot::IntegerConversion(
                                value.clone(),
                                destination,
                                Default::default(),
                            ),
                        );
                        let retained = classes.intern_shared_machine(&slot, width);
                        assert_eq!(classes.root(retained), classes.root(actual));
                        assert!(
                            matches!(slot.node().written_word_slot(), Some(WrittenWordSlot::IntegerConversion(_, _, output)) if output.get().is_none())
                        );
                        assert_eq!(KernelTermExport::integer_export_count(), exports);
                    }
                    let expected = classes.intern_typed_machine(&native, width);
                    assert_eq!(
                        classes.root(actual),
                        classes.root(expected),
                        "{destination:?} at {width:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn common_float_conversion_registration_matches_native_classes_without_export() {
        use crate::kernel::{KernelTermExport, KernelType, ProgramType};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            let native = T::opaque_conversion(
                format!(
                    "c_float32_to_{}",
                    crate::kernel::program_type_spelling(format.program_type())
                ),
                T::var(Variable(999974)),
            );
            let root = KernelTerm::numeric_float_convert(
                format.program_type(),
                ProgramType::Float32,
                KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999974)),
            )
            .unwrap();
            for width in [W::Bits8, W::Bits16, W::Bits32, W::Bits64, W::Bits128] {
                let mut classes = TermClasses::default();
                let exports = KernelTermExport::machine_export_count();
                let shared = classes.intern_shared_machine(&root, width);
                let written = classes.intern_typed_machine(&native, width);
                assert_eq!(
                    classes.root(shared),
                    classes.root(written),
                    "{format:?} {width:?}"
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn common_boolean_cast_registration_matches_native_classes() {
        use crate::kernel::KernelTermExport;
        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            let guard = crate::kernel::StoredConditionTerm::variable(Variable(999461));
            let slot = KernelTerm::from_written_word_slot(
                format,
                crate::kernel::WrittenWordSlot::BoolCast(format, guard.clone(), Default::default()),
            );
            let native = T::bool_cast_stored(format, guard);
            let root = KernelTermImport::default()
                .machine_arithmetic(format, &native)
                .unwrap();
            assert!(matches!(root.node(), N::BoolCast { .. }));
            for width in [W::Bits8, W::Bits16, W::Bits32, W::Bits64, W::Bits128] {
                let mut classes = TermClasses::default();
                let exports = KernelTermExport::machine_export_count();
                let shared = classes.intern_shared_machine(&root, width);
                let retained = classes.intern_shared_machine(&slot, width);
                let written = classes.intern_typed_machine(&native, width);
                assert_eq!(classes.root(shared), classes.root(retained));
                assert!(!slot.node().written_boolean_cast_has_native_output());
                assert_eq!(classes.root(shared), classes.root(written));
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
            let arguments = vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_value(argument),
            )];
            let application = crate::kernel::SharedPureApplication::intern_fixture(
                "graph_predicate".into(),
                arguments,
            );
            let root = KernelTermImport::default().boolean_call(&application);
            let to = MachineIntegerType::Int32;
            let cast = T::BoolCast {
                to,
                value: StoredConditionTerm::from_root(root.clone()).unwrap(),
            };

            let shared = classes.intern_typed_machine(&cast, W::Bits32);
            let written =
                T::bool_cast_stored(to, StoredConditionTerm::from_written_call(&application));
            let native = classes.intern_typed_machine(&written, W::Bits32);
            assert_eq!(shared, native);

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
            let reduced = KernelTerm::machine_word(canonical, bits & canonical.format().mask());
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
                vec![PureFunctionArgument::Value(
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
    fn captured_machine_call_registration_keeps_the_native_congruence_class() {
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
        let argument = PureFunctionArgument::SharedMachine(selected);
        let application = SharedPureApplication::intern_fixture(
            "captured_registration".into(),
            vec![
                argument,
                PureFunctionArgument::Integer(crate::kernel::IntegerTerm::constant_i64(7).into()),
            ],
        );
        let written = T::ClickFunctionApplication {
            name: application.name().into(),
            arguments: application.arguments().to_vec(),
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let mut classes = TermClasses::default();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let root = KernelTermImport::default().machine_call(format, &application);
            let width = W::of_machine_type(format);
            let native = classes.intern_typed_machine(&written, width);
            let retained = classes.intern_shared_machine(&root, width);
            assert_eq!(classes.root(native), classes.root(retained));
            assert!(!application.has_native_call_output());
        }
    }

    #[test]
    fn comparison_nodes_match_written_operands_across_formats_and_merges() {
        use crate::kernel::{CompareRelation as R, MachineOperandView as V};
        for format in crate::kernel::machine_integer::FORMATS {
            for relation in [
                R::Equal,
                R::LessThan,
                R::LessEqual,
                R::GreaterThan,
                R::GreaterEqual,
            ] {
                let _session = crate::kernel::VerificationSession::enter();
                let variable = T::var(Variable(982410));
                let other = T::var(Variable(982411));
                let left = T::written_binary(
                    format,
                    MachineBinaryOp::Add,
                    variable.clone(),
                    other.clone(),
                );
                let mut import = KernelTermImport::default();
                let shared_left = import.machine(format, &left);
                let shared_right = import.machine(format, &other);
                let written = [&left, &other].map(V::Old);
                let mut classes = TermClasses::default();
                let a = classes.machine_comparison_node(
                    format,
                    relation,
                    [V::Shared(&shared_left), V::Shared(&shared_right)],
                );
                let b = classes.machine_comparison_node(format, relation, written);
                assert_eq!(a, b, "{format:?} {relation:?}");
                for truth in [false, true] {
                    let operands = [V::Shared(&shared_left), V::Shared(&shared_right)];
                    let mut admitted_shared = TermClasses::default();
                    let mut admitted_written = TermClasses::default();
                    assert_eq!(
                        admitted_shared.admit_machine_comparison(format, relation, operands, truth),
                        a.is_some()
                    );
                    assert_eq!(
                        admitted_written.admit_machine_comparison(format, relation, written, truth),
                        a.is_some()
                    );
                    assert_eq!(
                        admitted_shared.knows_machine_comparison(format, relation, written, truth),
                        a.is_some()
                    );
                    assert_eq!(
                        admitted_written
                            .knows_machine_comparison(format, relation, operands, truth),
                        a.is_some()
                    );
                    assert!(
                        !admitted_shared
                            .knows_machine_comparison(format, relation, written, !truth)
                    );
                    assert!(
                        !admitted_written
                            .knows_machine_comparison(format, relation, operands, !truth)
                    );
                }

                classes.add_typed_equality(W::of_machine_type(format), &variable, &other);
                let again = classes.machine_comparison_node(
                    format,
                    relation,
                    [V::Shared(&shared_left), V::Shared(&shared_right)],
                );
                assert_eq!(a.map(|n| classes.root(n)), again.map(|n| classes.root(n)));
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
        for format in crate::kernel::machine_integer::FORMATS {
            let variable = T::var(Variable(982401));
            let literal = if format.format().bits() <= 32 {
                T::constant(1)
            } else {
                T::uint64_constant(1)
            };
            let child = T::written_binary(
                MachineIntegerType::UInt32,
                MachineBinaryOp::Add,
                variable.clone(),
                literal.clone(),
            );
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::ShiftRight,
            ] {
                for left in [variable.clone(), child.clone()] {
                    let term = T::written_binary(format, op, left, literal.clone());
                    let cancellation = T::written_binary(
                        format,
                        MachineBinaryOp::Subtract,
                        T::written_binary(
                            format,
                            MachineBinaryOp::Add,
                            term.clone(),
                            literal.clone(),
                        ),
                        literal.clone(),
                    );
                    let complement = T::written_unary(
                        format,
                        crate::kernel::MachineUnaryOp::BitwiseNot,
                        term.clone(),
                    );
                    for boxed in [term, cancellation, complement] {
                        let shared = KernelTermImport::default().machine(format, &boxed);
                        for observed in [
                            MachineIntegerType::UInt8,
                            MachineIntegerType::UInt16,
                            MachineIntegerType::Int32,
                            MachineIntegerType::UInt64,
                            MachineIntegerType::UInt128,
                        ] {
                            let _session = crate::kernel::VerificationSession::enter();
                            let width = W::of_machine_type(observed);
                            let observation = SharedMachineIntegerTerm::from_shared(
                                observed,
                                shared.with_machine_observation_type(observed),
                            )
                            .unwrap();
                            let mut classes = TermClasses::default();
                            let a = classes.intern_shared_machine(
                                observation.shared_operand().unwrap(),
                                width,
                            );
                            classes.intern_integer(&IntegerTerm::Machine(observation.clone()));
                            assert!(!observation.has_boxed_operand());
                            let b = classes.intern_typed_machine(&boxed, width);
                            assert_eq!(classes.root(a), classes.root(b), "{observed:?}: {boxed:?}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn shared_machine_registration_meets_legacy_classes_and_late_merges() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let width = W::of_machine_type(format);
            let variable = |id| T::var(Variable(id));
            let constant = |bits| T::literal_word(format, bits);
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
                    let boxed = T::written_binary(format, op, variable(981000), right.clone());
                    let shared = KernelTermImport::default().machine(format, &boxed);
                    let observation =
                        SharedMachineIntegerTerm::from_shared(format, shared.clone()).unwrap();
                    let mut classes = TermClasses::default();
                    let a = classes.intern_shared_machine(&shared, width);
                    assert!(!observation.has_boxed_operand());
                    let b = classes.intern_typed_machine(&boxed, width);
                    assert_eq!(classes.root(a), classes.root(b));
                    let observed = IntegerTerm::Machine(observation);
                    classes.intern_integer(&observed);
                    classes.add_typed_equality(width, &variable(981000), &constant(3));
                    let replaced = T::written_binary(format, op, constant(3), right);
                    let after = classes.intern_typed_machine(&replaced, width);
                    let again = classes.intern_shared_machine(&shared, width);
                    assert_eq!(classes.root(after), classes.root(again));
                }
            }
        }
    }
    #[test]
    fn shared_cast_registration_matches_legacy_across_widths() {
        use crate::kernel::machine_integer::FORMATS;
        let _session = crate::kernel::VerificationSession::enter();
        for source in FORMATS {
            for destination in FORMATS {
                let boxed = T::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                    value: Box::new(T::var(Variable(985101))),
                };
                let root = KernelTermImport::default()
                    .machine_arithmetic(destination, &boxed)
                    .unwrap();
                for observed in [
                    MachineIntegerType::UInt8,
                    MachineIntegerType::UInt16,
                    MachineIntegerType::Int32,
                    MachineIntegerType::UInt64,
                    MachineIntegerType::UInt128,
                ] {
                    let width = W::of_machine_type(observed);
                    let observation = SharedMachineIntegerTerm::from_shared(
                        observed,
                        root.with_machine_observation_type(observed),
                    )
                    .unwrap();
                    let mut classes = TermClasses::default();
                    let shared =
                        classes.intern_shared_machine(observation.shared_operand().unwrap(), width);
                    assert!(!observation.has_boxed_operand());
                    let legacy = classes.intern_typed_machine(&boxed, width);
                    assert_eq!(
                        classes.root(shared),
                        classes.root(legacy),
                        "{source:?} -> {destination:?} at {observed:?}"
                    );
                }
            }
        }
    }

    mod scaling_tests {
        include!("../../../scaling_tests/kernel/equality_graph/terms/shared_machine/tests.rs");
    }
}
