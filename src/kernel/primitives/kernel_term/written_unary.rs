//! Exact typed unary syntax retained by machine-valued fields.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

/// Arithmetic over declarations and literal bits needs no producer-specific output.
/// A cast preserves that property, but is outside the leaf-only predicate grammar.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum WrittenArithmetic {
    Leaves,
    Cast,
    Source,
}

impl WrittenArithmetic {
    pub(super) fn for_node(node: &KernelTermNode) -> Self {
        match node {
            KernelTermNode::Variable(_)
            | KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_) => Self::Leaves,
            KernelTermNode::MachineBinary {
                arguments: [left, right],
                ..
            } => left
                .0
                .key
                .0
                .written_arithmetic
                .max(right.0.key.0.written_arithmetic),
            KernelTermNode::MachineUnary { operand, .. } => operand.0.key.0.written_arithmetic,
            KernelTermNode::MachineCast { operand, .. } => {
                Self::Cast.max(operand.0.key.0.written_arithmetic)
            }
            other => match other.written_word_slot() {
                Some(WrittenWordSlot::Leaf(..)) => Self::Leaves,
                Some(WrittenWordSlot::Compound(word)) if !word.has_written_source() => Self::Cast,
                _ => Self::Source,
            },
        }
    }
}

impl KernelTerm {
    pub(in crate::kernel) fn retains_written_arithmetic_source(&self) -> bool {
        matches!(
            self.node(),
            KernelTermNode::MachineUnary { .. } | KernelTermNode::MachineBinary { .. }
        ) && self.0.key.0.written_arithmetic == WrittenArithmetic::Source
    }
}

/// A node key retains the typed child without making a root own its cached output.
#[derive(Clone)]
pub struct StoredMachineUnary(Arc<UnaryData>);

struct UnaryData {
    key: NodeKey,
    storage_key: OnceLock<ScalarStorageKey>,
}

impl StoredMachineUnary {
    #[cfg(test)]
    pub(in crate::kernel) fn from_root(root: &KernelTerm) -> Self {
        debug_assert!(matches!(root.node(), KernelTermNode::MachineUnary { .. }));
        Self(Arc::new(UnaryData {
            key: root.0.key.clone(),
            storage_key: OnceLock::new(),
        }))
    }

    pub(in crate::kernel) fn storage_key(&self) -> &ScalarStorageKey {
        self.0.storage_key.get_or_init(|| {
            let (format, op, child) = self.parts();
            ScalarStorageKey::word_unary(format, op, child)
        })
    }

    pub(in crate::kernel) fn root(&self) -> KernelTerm {
        KernelTerm::from_node_key(self.0.key.clone())
    }

    pub(crate) fn parts(&self) -> (MachineIntegerType, MachineUnaryOp, &KernelTerm) {
        let KernelTermNode::MachineUnary {
            format,
            operator,
            operand,
        } = &self.0.key.0.node
        else {
            unreachable!("typed unary producer");
        };
        (*format, *operator, operand)
    }
}

impl std::fmt::Debug for StoredMachineUnary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (format, op, child) = self.parts();
        f.debug_struct("Unary")
            .field("format", &format)
            .field("op", &op)
            .field("operand", &MachineOperandView::Shared(child))
            .finish()
    }
}
impl PartialEq for StoredMachineUnary {
    fn eq(&self, other: &Self) -> bool {
        self.storage_key() == other.storage_key()
    }
}
impl Eq for StoredMachineUnary {}
impl PartialOrd for StoredMachineUnary {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredMachineUnary {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.storage_key().cmp(other.storage_key())
    }
}
impl std::hash::Hash for StoredMachineUnary {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.storage_key().hash(state);
    }
}

impl KernelTermExport {
    #[cfg(test)]
    pub(super) fn check_written_operator(root: &KernelTerm) -> Result<(), &'static str> {
        if root.0.key.0.known_machine_output {
            return Ok(());
        }
        let mut pending = vec![root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            if node.0.key.0.known_machine_output || !visited.insert(node.id()) {
                continue;
            }
            match node.node() {
                KernelTermNode::MachineBinary { arguments, .. } => {
                    pending.extend(arguments.iter().rev())
                }
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => pending.push(operand),
                _ => {
                    KernelTermExport::machine(node)?;
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum WrittenOperatorImport {
    Machine,
    Arithmetic,
    Retained,
}

impl KernelTermImport {
    pub(in crate::kernel::primitives) fn machine_operator_input(
        &mut self,
        root: &KernelTerm,
        result: MachineIntegerType,
    ) -> Option<KernelTerm> {
        self.import_written_operator(root, result, WrittenOperatorImport::Machine)
    }

    pub(in crate::kernel::primitives) fn retained_operator_input(
        &mut self,
        root: &KernelTerm,
        result: MachineIntegerType,
    ) -> KernelTerm {
        self.import_written_operator(root, result, WrittenOperatorImport::Retained)
            .expect("retained machine operands")
    }

    /// Reinterpret a retained written operator for a numeric or partial arithmetic import.
    /// An old variable's declaration may resolve to a selected load only in this import.
    pub(super) fn import_written_operator(
        &mut self,
        root: &KernelTerm,
        result: MachineIntegerType,
        mode: WrittenOperatorImport,
    ) -> Option<KernelTerm> {
        use WrittenWordSlot as Slot;
        use std::collections::HashMap;
        // A shared child may be a numeric operand on one edge and a
        // retained arm or fold body on another, even at the same width.
        #[derive(Clone, Copy, PartialEq, Eq, Hash)]
        enum Input {
            Machine(MachineIntegerType, WrittenOperatorImport),
            Float,
        }
        use Input::{Float, Machine};

        let mut memo: HashMap<(u64, Input), KernelTerm> = HashMap::new();
        let mut stack = vec![(root, Machine(result, mode), false)];
        while let Some((node, input, ready)) = stack.pop() {
            let key = (node.id(), input);
            if memo.contains_key(&key) {
                continue;
            }
            // A conversion is typed by its signature even when the caller
            // observes the result at another signedness. Follow conversions,
            // choices and match bodies on this same stack. Float arithmetic
            // and calls already keep the chosen operand spellings.
            if let KernelTermNode::FloatConvert {
                source,
                destination,
                operand,
            } = node.node()
            {
                if let Machine(width, WrittenOperatorImport::Machine) = input
                    && self.exact_field_inputs
                {
                    memo.insert(key, node.with_machine_observation_type(width));
                    continue;
                }
                let child = match MachineIntegerType::from_program_type(*source) {
                    Some(width) => Machine(width, WrittenOperatorImport::Machine),
                    None => Float,
                };
                if !ready {
                    stack.push((node, input, true));
                    stack.push((operand, child, false));
                    continue;
                }
                let value = &memo[&(operand.id(), child)];
                let converted = if value == operand {
                    node.clone()
                } else {
                    KernelTerm::numeric_float_convert(*destination, *source, value.clone()).ok()?
                };
                memo.insert(
                    key,
                    match input {
                        Machine(width, _) => converted.with_machine_observation_type(width),
                        Float => converted,
                    },
                );
                continue;
            }
            let Machine(result, mode) = input else {
                let bodies = match node.node() {
                    KernelTermNode::If { arguments } => &arguments[1..],
                    KernelTermNode::Match(matched) => &matched.arguments[1..],
                    _ => {
                        memo.insert(key, node.clone());
                        continue;
                    }
                };
                if !ready {
                    stack.push((node, Float, true));
                    stack.extend(bodies.iter().rev().map(|body| (body, Float, false)));
                    continue;
                }
                let body = |root: &KernelTerm| &memo[&(root.id(), Float)];
                let updated = if bodies.iter().all(|root| root == body(root)) {
                    node.clone()
                } else {
                    match node.node() {
                        KernelTermNode::If {
                            arguments: [guard, yes, no],
                        } => KernelTerm::conditional_raw(
                            node.ty().clone(),
                            [guard.clone(), body(yes).clone(), body(no).clone()],
                        ),
                        KernelTermNode::Match(matched) => {
                            let mut updated = matched.clone();
                            for root in &mut updated.arguments[1..] {
                                *root = body(root).clone();
                            }
                            updated.into_term()
                        }
                        _ => unreachable!("selected float branches"),
                    }
                };
                memo.insert(key, updated);
                continue;
            };
            let projected = match node.node() {
                KernelTermNode::MachineUnary { .. } if mode == WrittenOperatorImport::Retained => {
                    node.with_machine_observation_type(result)
                }
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => {
                    if !ready {
                        stack.push((node, input, true));
                        stack.push((operand, Machine(*format, mode), false));
                        continue;
                    }
                    let child = &memo[&(operand.id(), Machine(*format, mode))];
                    if child == operand {
                        node.with_machine_observation_type(result)
                    } else {
                        KernelTerm::machine_unary_shared(*format, *operator, child.clone())
                            .with_machine_observation_type(result)
                    }
                }
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments: [left, right],
                } => {
                    let right_format =
                        MachineOperandView::Shared(right).binary_right_format(*operator, *format);
                    if !ready {
                        stack.push((node, input, true));
                        stack.push((right, Machine(right_format, mode), false));
                        stack.push((left, Machine(*format, mode), false));
                        continue;
                    }
                    let a = &memo[&(left.id(), Machine(*format, mode))];
                    let b = &memo[&(right.id(), Machine(right_format, mode))];
                    if a == left && b == right {
                        node.with_machine_observation_type(result)
                    } else {
                        KernelTerm::machine_binary_shared_as(
                            result,
                            *format,
                            *operator,
                            [a.clone(), b.clone()],
                        )
                    }
                }
                KernelTermNode::MachineLiteral(_) | KernelTermNode::ThreadHandle(_) => {
                    node.with_machine_observation_type(result)
                }
                KernelTermNode::Variable(name) => {
                    // Resolve a registered name only where a numeric import
                    // would read its cell. Exact arithmetic cannot replace
                    // a required read with the spelling of the variable.
                    if !crate::kernel::eval::is_load_variable(name) {
                        node.with_machine_observation_type(result)
                    } else if mode == WrittenOperatorImport::Arithmetic {
                        if crate::kernel::registered_load_kind_for_variable(name).is_some() {
                            self.registered_variable_read(result, name)?
                        } else {
                            node.with_machine_observation_type(result)
                        }
                    } else {
                        self.registered_variable_read(result, name)
                            .unwrap_or_else(|| node.with_machine_observation_type(result))
                    }
                }
                // A held read, a Click call's argument envelope and a guard
                // keep their own selection. Only names inside the machine
                // arithmetic itself can resolve to loads during this import.
                KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::BoolCast { .. }
                | KernelTermNode::ApplicationCount(_)
                | KernelTermNode::Call { .. } => node.with_machine_observation_type(result),
                KernelTermNode::IntegerToMachine { operand, .. } => {
                    if mode == WrittenOperatorImport::Arithmetic
                        && operand.has_opaque_observation_boundary()
                    {
                        return None;
                    }
                    node.with_machine_observation_type(result)
                }
                KernelTermNode::MachineCast { .. }
                | KernelTermNode::If { .. }
                | KernelTermNode::Match(_)
                | KernelTermNode::Fold(_)
                | KernelTermNode::MachineWordCall { .. }
                    if mode == WrittenOperatorImport::Machine && self.exact_field_inputs =>
                {
                    node.with_machine_observation_type(result)
                }
                KernelTermNode::Fold(fold) => {
                    let width = MachineIntegerType::Int32;
                    if fold.result_type() != &KernelType::Program(ProgramType::Int32) {
                        return None;
                    }
                    let retained = WrittenOperatorImport::Retained;
                    if !ready {
                        stack.push((node, input, true));
                        stack.extend(
                            fold.arguments
                                .iter()
                                .rev()
                                .map(|child| (child, Machine(width, retained), false)),
                        );
                        continue;
                    }
                    let arguments = fold
                        .arguments
                        .each_ref()
                        .map(|child| memo[&(child.id(), Machine(width, retained))].clone());
                    if arguments == fold.arguments {
                        node.with_machine_observation_type(result)
                    } else {
                        KernelFold {
                            arguments,
                            ..fold.clone()
                        }
                        .into_term()
                        .with_machine_observation_type(result)
                    }
                }
                KernelTermNode::Match(matched) if matches!(matched.result_type, KernelType::Program(ty) if MachineIntegerType::from_program_type(ty).is_some()) =>
                {
                    let retained = WrittenOperatorImport::Retained;
                    let arms = &matched.arguments[1..];
                    if !ready {
                        stack.push((node, input, true));
                        stack.extend(
                            arms.iter()
                                .rev()
                                .map(|body| (body, Machine(result, retained), false)),
                        );
                        continue;
                    }
                    if arms
                        .iter()
                        .all(|body| memo[&(body.id(), Machine(result, retained))] == *body)
                    {
                        node.with_machine_observation_type(result)
                    } else {
                        let mut updated = matched.clone();
                        updated.result_type = KernelType::Program(result.program_type());
                        for body in &mut updated.arguments[1..] {
                            *body = memo[&(body.id(), Machine(result, retained))].clone();
                        }
                        updated.into_term()
                    }
                }
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => {
                    if !ready {
                        stack.push((node, input, true));
                        stack.push((operand, Machine(*source, mode), false));
                        continue;
                    }
                    let child = &memo[&(operand.id(), Machine(*source, mode))];
                    if child == operand {
                        node.with_machine_observation_type(result)
                    } else {
                        KernelTerm::machine_cast_shared(
                            *encoding,
                            *source,
                            *destination,
                            child.clone(),
                        )
                        .with_machine_observation_type(result)
                    }
                }
                KernelTermNode::If {
                    arguments: [guard, yes, no],
                } => {
                    if !ready {
                        stack.push((node, input, true));
                        stack.push((no, Machine(result, mode), false));
                        stack.push((yes, Machine(result, mode), false));
                        continue;
                    }
                    KernelTerm::machine_if_shared(
                        result,
                        [
                            guard.clone(),
                            memo[&(yes.id(), Machine(result, mode))].clone(),
                            memo[&(no.id(), Machine(result, mode))].clone(),
                        ],
                    )
                }
                KernelTermNode::IntegerAddress { .. } => {
                    if mode == WrittenOperatorImport::Arithmetic {
                        return None;
                    }
                    node.with_machine_observation_type(result)
                }
                KernelTermNode::MachineObservationInput { observation, .. } => {
                    let child = observation.written_producer();
                    if !ready {
                        stack.push((node, input, true));
                        stack.push((child, Machine(result, mode), false));
                        continue;
                    }
                    memo[&(child.id(), Machine(result, mode))].clone()
                }
                KernelTermNode::ImportedScalar(input)
                    if MachineIntegerType::from_program_type(input.carrier()).is_none() =>
                {
                    return None;
                }
                source if let Some(call) = source.written_word_call_input() => {
                    match call.typed(result, self) {
                        Some(typed) => typed,
                        None if mode == WrittenOperatorImport::Arithmetic => return None,
                        None => call.retained(result),
                    }
                }
                source
                    if let Some(slot) = source.written_word_slot()
                        && !matches!(slot, Slot::Float(_) | Slot::Call(_)) =>
                {
                    // Process retained operators and unsized variables with the
                    // same worklist and load policy as direct operator children.
                    let child = match slot {
                        Slot::Produced(value) => Some(value.operand_root()),
                        Slot::Compound(word) => Some(word.argument_root()),
                        Slot::Leaf(WrittenOperandLeaf::Variable(name), ..) => Some(name.root()),
                        _ => None,
                    };
                    if let Some(child) = child {
                        if !ready {
                            stack.push((node, input, true));
                            stack.push((child, Machine(result, mode), false));
                            continue;
                        }
                        memo[&(child.id(), Machine(result, mode))].clone()
                    } else {
                        match slot {
                            Slot::Address(..) if mode == WrittenOperatorImport::Arithmetic => {
                                return None;
                            }
                            Slot::IntegerConversion(value, _, _)
                                if mode == WrittenOperatorImport::Arithmetic
                                    && value.root().has_opaque_observation_boundary() =>
                            {
                                return None;
                            }
                            Slot::MixedCall(call) if mode == WrittenOperatorImport::Machine => {
                                self.machine_call(result, &call.application())
                            }
                            Slot::MixedCall(call) => {
                                Self::click_call_root(result, &call.application())
                            }
                            _ => slot.opened(result),
                        }
                    }
                }
                KernelTermNode::MachineWordCall { name, arguments } => {
                    match self.machine_word_call(result, name, MachineCallWords::Shared(arguments))
                    {
                        Some(typed) => typed,
                        None if mode == WrittenOperatorImport::Arithmetic => return None,
                        None => {
                            let slots = arguments
                                .iter()
                                .cloned()
                                .map(Slot::rewritten_argument)
                                .collect::<Option<Vec<_>>>()?;
                            KernelTerm::written_word_call(result, name.clone(), slots)
                        }
                    }
                }
                _ => return None,
            };
            memo.insert(key, projected);
        }
        memo.remove(&(root.id(), Machine(result, mode)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{VerificationSession, eval};

    #[test]
    fn unary_import_retains_a_shared_prefix_and_refuses_a_nonword_child() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut child = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(1024921),
        );
        for _ in 0..64 {
            child = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [child.clone(), child],
            );
        }
        let root =
            KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, child.clone());
        let before = KernelTermExport::machine_export_count();
        let mut import = KernelTermImport::for_exact_field_inputs();
        let output = import.machine_operator_input(&root, format).unwrap();
        assert_eq!(output, root);
        let view = MachineOperandView::Shared(&output);
        let Some((width, MachineUnaryOp::BitwiseNot, MachineOperandView::Shared(operand))) =
            view.unary()
        else {
            panic!("retained complement");
        };
        assert_eq!(width, format);
        assert_eq!(operand, &child);
        assert!(view.cast().is_none());
        assert!(format!("{:?}", output.node()).contains("BitwiseNot"));
        assert!(!child.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);

        let invalid = KernelTerm::integer_literal(12.into());
        assert!(import.machine_operator_input(&invalid, format).is_none());
        let root = KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, invalid);
        assert!(import.machine_operator_input(&root, format).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn complement_reads_low_bits_and_preserves_the_entire_written_literal() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = (1u128 << 110) | 0x9abc;
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let literal = KernelTerm::written_machine_literal(format, bits);
            let exports = KernelTermExport::machine_export_count();
            let complement = KernelTerm::machine_unary_shared(
                format,
                MachineUnaryOp::BitwiseNot,
                literal.clone(),
            );
            let result = MachineOperandView::Shared(&complement);
            let Some((width, MachineUnaryOp::BitwiseNot, MachineOperandView::Shared(child))) =
                result.unary()
            else {
                panic!("retained complement")
            };
            assert_eq!(width, format);
            assert_eq!(child, &literal);
            let view = MachineOperandView::Shared(child);
            assert_eq!(view.written_literal_bits(), Some((format, bits)));
            assert!(view.written_literal().is_none());
            match format {
                MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                    assert_eq!(result.word32_constant(), Some(!(bits as u32)))
                }
                MachineIntegerType::Int64 => {
                    assert_eq!(result.int64_constant(), Some(!(bits as i64)))
                }
                MachineIntegerType::UInt64 => {
                    assert_eq!(result.uint64_constant(), Some(!(bits as u64)))
                }
                _ => unreachable!(),
            }
            assert!(format!("{:?}", child.node()).contains(&bits.to_string()));
            assert!(!child.has_exported_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn exact_operator_import_keeps_the_read_and_cast_without_exporting_either() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let read = KernelTerm::scalar_read_descriptor(
            format,
            &ProgramPoint::starting_at(&SymbolicMemory::new()),
            &Address::symbolic(Variable(1024923)),
            LoadKind::Int32,
        )
        .unwrap();
        let cast = KernelTerm::machine_cast_shared(
            crate::kernel::MachineCastSpelling::Generic,
            MachineIntegerType::UInt32,
            format,
            KernelTerm::machine_word(MachineIntegerType::UInt32, 7),
        );
        let root =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [read.clone(), cast]);
        let before = KernelTermExport::machine_export_count();
        let imported = KernelTermImport::for_exact_field_inputs()
            .machine_operator_input(&root, format)
            .unwrap();
        assert_eq!(imported, root);
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(!read.has_cached_machine_leaf());
    }

    #[test]
    fn retained_complement_separates_a_written_name_from_its_registered_numeric_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1024922));
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let name = crate::kernel::eval::load_variable_for_cell_with_origin(
            &point,
            &cell,
            LoadKind::Int32,
            4,
            &point,
        );
        let format = MachineIntegerType::Int32;
        let word = KernelTerm::machine_unary_shared(
            format,
            MachineUnaryOp::BitwiseNot,
            crate::kernel::test_terms::int32_var(name),
        );
        let exports = KernelTermExport::machine_export_count();
        let mut ordinary = KernelTermImport::default();
        let mut exact = KernelTermImport::for_exact_field_inputs();
        let numeric = ordinary.machine_operator_input(&word, format).unwrap();
        let written = exact.machine_operator_input(&word, format).unwrap();
        assert_eq!(written, word);
        assert_eq!(
            ordinary.import_written_operator(&word, format, WrittenOperatorImport::Arithmetic),
            Some(numeric.clone())
        );
        assert!(
            exact
                .import_written_operator(&word, format, WrittenOperatorImport::Arithmetic)
                .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(matches!(
            numeric.children()[0].node(),
            KernelTermNode::MemoryLoad { .. }
        ));
        assert!(
            matches!(written.children()[0].node(), KernelTermNode::Variable(id) if *id == name)
        );
        let child = &word.children()[0];
        assert_eq!(MachineOperandView::Shared(child).variable(), Some(&name));
        assert!(!child.has_exported_machine_leaf());
    }

    #[test]
    fn operator_word_calls_keep_unsized_arguments_and_resolve_sized_numeric_names() {
        use crate::kernel::test_terms::{int32_literal, int32_var};
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let name = crate::kernel::eval::load_variable_for_cell_with_origin(
            &point,
            &Address::symbolic(Variable(1024928)),
            LoadKind::Int32,
            4,
            &point,
        );
        let format = MachineIntegerType::Int64;
        let call = |arg| {
            KernelTerm::written_word_call(
                format,
                "width".into(),
                [WrittenWordSlot::rewritten_argument(arg).unwrap()],
            )
        };
        let variable = int32_var(name);
        let bare = call(variable.clone());
        let argument = crate::kernel::test_terms::int32_add(variable, int32_literal(2));
        let sized = call(argument.clone());
        let exports = KernelTermExport::machine_export_count();
        let mut import = KernelTermImport::default();
        assert!(
            import
                .import_written_operator(&bare, format, WrittenOperatorImport::Arithmetic)
                .is_none()
        );
        assert_eq!(
            import.import_written_operator(&bare, format, WrittenOperatorImport::Machine),
            Some(bare.clone())
        );
        let exact = KernelTermImport::for_exact_field_inputs()
            .import_written_operator(&sized, format, WrittenOperatorImport::Machine)
            .unwrap();
        assert_eq!(exact.children(), &[argument]);
        let numeric = import
            .import_written_operator(&sized, format, WrittenOperatorImport::Arithmetic)
            .unwrap();
        assert!(matches!(
            numeric.children()[0].children()[0].node(),
            KernelTermNode::MemoryLoad { .. }
        ));
        assert_eq!(
            numeric.children()[0].ty(),
            &KernelType::Program(ProgramType::Int32)
        );
        for input in [&bare, &sized] {
            assert!(!input.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_cast_and_choice_import_resolve_only_numeric_load_names() {
        use crate::kernel::test_terms::{int32_literal, int32_var};
        use MachineIntegerType::{Int32, UInt32};
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let name = crate::kernel::eval::load_variable_for_cell_with_origin(
            &point,
            &Address::symbolic(Variable(1024926)),
            LoadKind::Int32,
            4,
            &point,
        );
        let guard = StoredConditionTerm::variable(Variable(1024927));
        let cast = KernelTerm::fixture_written_cast(Int32, UInt32, int32_var(name));
        let choice = KernelTerm::fixture_written_choice(
            Int32,
            guard.clone(),
            [int32_var(name), int32_literal(3)],
        );
        let exports = KernelTermExport::machine_export_count();
        for (input, index) in [(&cast, 0), (&choice, 1)] {
            let exact = KernelTermImport::for_exact_field_inputs()
                .import_written_operator(input, UInt32, WrittenOperatorImport::Machine)
                .unwrap();
            let numeric = KernelTermImport::default()
                .import_written_operator(input, UInt32, WrittenOperatorImport::Arithmetic)
                .unwrap();
            assert!(
                matches!(exact.children()[index].node(), KernelTermNode::Variable(id) if *id == name)
            );
            assert!(matches!(
                numeric.children()[index].node(),
                KernelTermNode::MemoryLoad { .. }
            ));
            let ty = if index == 0 {
                ProgramType::Int32
            } else {
                ProgramType::UInt32
            };
            assert_eq!(numeric.children()[index].ty(), &KernelType::Program(ty));
            if index == 1 {
                assert_eq!(numeric.children()[0], guard.kernel_operand());
                assert_eq!(numeric.children()[2], exact.children()[2]);
            }
            assert!(!input.written_compound_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn operator_import_borrows_exact_read_and_variable_slots_at_the_requested_width() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(1024925));
        let name = crate::kernel::eval::load_variable_for_cell_with_origin(
            &point,
            &cell,
            LoadKind::Int32,
            4,
            &point,
        );
        let format = MachineIntegerType::UInt32;
        let spelling = crate::kernel::test_terms::int32_var(name);
        let named = KernelTerm::owned_imported_scalar(
            ProgramType::Int32,
            WrittenWordSlot::rewritten_argument(spelling.clone()).unwrap(),
        );
        let selected = WrittenMachineRead::named(point, Box::new(cell), LoadKind::Int32);
        let descriptor = selected.producer(format);
        let read = KernelTerm::owned_imported_scalar(
            ProgramType::Int32,
            WrittenWordSlot::Read(selected, Default::default()),
        );
        let operator = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [named.clone(), read.clone()],
        );
        let exports = KernelTermExport::machine_export_count();
        let exact = KernelTermImport::for_exact_field_inputs()
            .import_written_operator(&operator, format, WrittenOperatorImport::Machine)
            .unwrap();
        assert_eq!(
            exact.children(),
            &[
                spelling.with_machine_observation_type(format),
                descriptor.clone()
            ]
        );
        for mode in [
            WrittenOperatorImport::Machine,
            WrittenOperatorImport::Arithmetic,
            WrittenOperatorImport::Retained,
        ] {
            let numeric = KernelTermImport::default()
                .import_written_operator(&operator, format, mode)
                .unwrap();
            assert!(matches!(
                numeric.children()[0].node(),
                KernelTermNode::MemoryLoad { .. }
            ));
            assert_eq!(numeric.children()[0].ty(), descriptor.ty());
            assert_eq!(numeric.children()[1], descriptor);
        }
        let Some(WrittenWordSlot::Read(_, output)) = read.node().written_word_slot() else {
            panic!("selected read");
        };
        assert!(output.get().is_none());
        let Some(WrittenWordSlot::Leaf(_, output)) = named.node().written_word_slot() else {
            panic!("written variable");
        };
        assert!(output.get().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn operator_import_borrows_typed_word_calls_at_their_written_argument_widths() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_var};
        let _session = VerificationSession::enter();
        let result = MachineIntegerType::Int64;
        let source = MachineIntegerType::UInt32;
        let name = int32_var(Variable(1024927));
        let literal = KernelTerm::machine_word(source, u32::MAX.into());
        let viewed = literal.with_machine_observation_type(MachineIntegerType::Int32);
        let sum = int32_add(name.clone(), int32_literal(5));
        let call = |arg| KernelTerm::machine_word_call(result, "operand".into(), vec![arg]);
        let bare = call(name.clone());
        let retained = KernelTerm::written_word_call(
            result,
            "operand".into(),
            [WrittenWordSlot::rewritten_argument(name).unwrap()],
        );
        let typed =
            KernelTerm::machine_word_call(result, "sized".into(), vec![viewed, sum.clone()]);
        let expected = KernelTerm::machine_word_call(result, "sized".into(), vec![literal, sum]);
        let exports = KernelTermExport::machine_export_count();
        for mode in [
            WrittenOperatorImport::Machine,
            WrittenOperatorImport::Arithmetic,
            WrittenOperatorImport::Retained,
        ] {
            let mut import = KernelTermImport::default();
            assert_eq!(
                import.import_written_operator(&typed, result, mode),
                Some(expected.clone())
            );
            assert_eq!(
                import.import_written_operator(&bare, result, mode),
                (mode != WrittenOperatorImport::Arithmetic).then(|| retained.clone())
            );
        }
        assert!(!retained.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn operator_import_resolves_integer_names_inside_float_conversions_without_export() {
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(1024926));
        let name =
            eval::load_variable_for_cell_with_origin(&point, &cell, LoadKind::Int32, 4, &point);
        let width = MachineIntegerType::UInt32;
        let spelling = crate::kernel::test_terms::int32_var(name);
        let lift = KernelTerm::float_convert(
            KernelFloatType::Float64,
            ProgramType::Int32,
            spelling.clone(),
        )
        .unwrap();
        let branch = KernelTerm::conditional_raw(
            lift.ty().clone(),
            [
                KernelTerm::boolean_literal(true),
                lift.clone(),
                lift.clone(),
            ],
        );
        let round_trip =
            KernelTerm::numeric_float_convert(ProgramType::Int32, ProgramType::Float64, branch)
                .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        let exact = KernelTermImport::for_exact_field_inputs()
            .import_written_operator(&round_trip, width, WrittenOperatorImport::Machine)
            .unwrap();
        assert_eq!(exact, round_trip.with_machine_observation_type(width));
        assert_eq!(exact.children()[0].children()[1], lift);
        for mode in [
            WrittenOperatorImport::Machine,
            WrittenOperatorImport::Arithmetic,
            WrittenOperatorImport::Retained,
        ] {
            let root = KernelTermImport::default()
                .import_written_operator(&round_trip, width, mode)
                .unwrap();
            assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt32));
            let arms = &root.children()[0].children()[1..];
            assert_eq!(arms[0], arms[1]);
            let read = &arms[0].children()[0];
            assert_eq!(read.ty(), spelling.ty());
            assert!(matches!(read.node(), KernelTermNode::MemoryLoad { .. }));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

    #[test]
    fn operator_import_reads_observations_at_each_operand_width_without_export() {
        let _session = VerificationSession::enter();
        let source = MachineIntegerType::Int32;
        let result = MachineIntegerType::UInt32;
        let value = crate::kernel::test_terms::int32_literal(u32::MAX - 6);
        let observed = KernelTerm::machine_observation_leaf(
            source,
            SharedMachineIntegerTerm::from_shared(source, value.clone()).unwrap(),
        );
        let operator = KernelTerm::machine_binary_shared(
            result,
            MachineBinaryOp::Add,
            [observed.clone(), observed],
        );
        let expected = value.with_machine_observation_type(result);
        let exports = KernelTermExport::machine_export_count();
        for mode in [
            WrittenOperatorImport::Machine,
            WrittenOperatorImport::Arithmetic,
            WrittenOperatorImport::Retained,
        ] {
            let imported = KernelTermImport::default()
                .import_written_operator(&operator, result, mode)
                .unwrap();
            assert_eq!(imported.children(), &[expected.clone(), expected.clone()]);
        }
        assert!(!value.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn address_operator_keeps_its_source_but_is_not_an_arithmetic_input() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let source = Address::symbolic(Variable(1024924));
        let input = KernelTerm::numeric_address_term(format, &source, AddressObjectClass::NONE);
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::BitwiseAnd,
            [input.clone(), KernelTerm::machine_word(format, 7)],
        );
        let exports = KernelTermExport::machine_export_count();
        for mode in [
            WrittenOperatorImport::Machine,
            WrittenOperatorImport::Retained,
        ] {
            let imported = KernelTermImport::default()
                .import_written_operator(&root, format, mode)
                .unwrap();
            assert_eq!(imported, root);
            assert_eq!(imported.children()[0], input);
        }
        assert!(
            KernelTermImport::default()
                .import_written_operator(&root, format, WrittenOperatorImport::Arithmetic)
                .is_none()
        );
        assert!(!input.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
