//! Shared machine reconstruction for checking and scoped rewriting.
//! This is not lowering: stored operands keep their exact syntax.
use super::*;

thread_local! {
    static BINARY_RESULTS: std::cell::RefCell<HashMap<(MachineIntegerType, MachineBinaryOp, u64, u64), KernelTerm>> = Default::default();
    static COMPARISON_OPERANDS: std::cell::RefCell<HashMap<u64, KernelTerm>> = Default::default();
}

pub(super) fn clear() {
    BINARY_RESULTS.with(|cache| cache.borrow_mut().clear());
    COMPARISON_OPERANDS.with(|cache| cache.borrow_mut().clear());
}

impl TermRewrite<'_> {
    /// Checking-only reconstruction shared with arithmetic comparison. The
    /// operands stay in the shared arena; syntax work uses the same memo.
    pub(in crate::kernel) fn machine_binary_reading(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        left: KernelTerm,
        right: KernelTerm,
    ) -> KernelTerm {
        comparison_binary(format, op, left, right)
    }

    /// Resolve a variable at its use type without re-importing a
    /// declaration as a load or exporting the substituted producer.
    fn rewrite_machine_variable(
        &mut self,
        term: &KernelTerm,
        variable: Variable,
        format: MachineIntegerType,
    ) -> Option<KernelTerm> {
        use TypedProgramValueReplacement as Replacement;
        self.reserve_machine_variable_once(variable);
        if self.checked_work_exhausted() {
            return None;
        }
        if let Some(value) = self.bound_word(variable) {
            return Some(match value {
                Replacement::Variable(name) => {
                    KernelTerm::variable(KernelType::Program(format.program_type()), name)
                }
                Replacement::Root(root) => {
                    // Reading a machine word with different signedness keeps
                    // its syntax. A float needs an explicit conversion.
                    if FloatOperandView::from_shared(&root).is_some() {
                        self.unsupported_integer_scope = true;
                        return None;
                    }
                    root.with_machine_observation_type(format)
                }
                Replacement::Machine(value) => {
                    KernelTerm::retained_machine_operand(format, value.operand_view())
                }
                Replacement::Pointer(_) => unreachable!("only scalar replacements"),
            });
        }
        if let Some(to) = self.variable_source_replacement(variable) {
            return Some(self.bit_replacement_operand(format, to));
        }
        if let Some((rewritten, cell)) = self.resolved_word(variable) {
            if let Some(value) = cell {
                return Some(KernelTerm::retained_machine_operand(
                    format,
                    value.operand_view(),
                ));
            }
            if self.comparison_arithmetic || rewritten != variable {
                return crate::kernel::eval::registered_scalar_read_term(&rewritten, format);
            }
        }
        (!self.checked_work_exhausted()).then(|| term.clone())
    }

    /// A registered declaration can select its load without being the read's
    /// producer. A descriptor source names the cell at the observed memory,
    /// while an opaque input keeps the exact identity of its selected load.
    fn matches_read_or_address_source(
        &mut self,
        candidate: MachineOperandView<'_>,
        source: &KernelTerm,
    ) -> bool {
        let view = MachineOperandView::Shared(source);
        if let Some(variable) = view.variable() {
            return crate::kernel::is_load_variable(variable)
                && crate::kernel::registered_load_read_for_variable(variable).is_some_and(
                    |read| candidate.written_scalar_key().matches_written_read(&read),
                );
        }
        if view.read_kind().is_none() && view.integer_address().is_none() {
            return false;
        }
        self.visit();
        if self.checked_work_exhausted() {
            return false;
        }
        if matches!(source.node(), KernelTermNode::MemoryLoad { .. }) {
            return candidate
                .read()
                .is_some_and(|read| view.read() == Some(read));
        }
        view.same_predicate_operand(candidate)
    }

    /// Reconstruct shared arithmetic, including Integer conversion leaves.
    /// Comparison mode simplifies arithmetic; substitution preserves raw
    /// operators, and exact Integer congruence also preserves raw casts.
    /// Only comparison results cross queries.
    /// Native opaque replacements remain exact leaves beneath shared parents.
    pub(in crate::kernel) fn shared_machine_operand(
        &mut self,
        root: &KernelTerm,
    ) -> Option<KernelTerm> {
        self.shared_machine_operand_with_match_policy(root, false)
    }

    pub(super) fn shared_machine_operand_with_match_policy(
        &mut self,
        root: &KernelTerm,
        preserve_root_match: bool,
    ) -> Option<KernelTerm> {
        // Only the ordinary comparison scope may share work between queries.
        // A nested binder's renamed/opaque reads use this traversal's own memo.
        let cacheable = !preserve_root_match
            && self.conditions.is_none()
            && self.comparison_arithmetic
            && self.resolve_registered_loads
            && self.scope.program_values.iter().all(|(a, b)| a == b)
            && self.scope.integer.iter().all(|(a, b)| a == b)
            && self.scope.algebraic.iter().all(|(a, b)| a == b);
        let local = std::cell::RefCell::new(HashMap::<u64, KernelTerm>::new());
        let shared_cache = self
            .shared_machine_cache
            .get_or_insert_with(Default::default)
            .clone();
        let scope_id = self.scope_id;
        let source_disabled = self.source_disabled;
        let integer_shadowed = self.integer_shadowed;
        let resolve_reads = self.resolve_registered_loads;
        let preserve = |term: &KernelTerm| preserve_root_match && term == root;
        let key = |term: &KernelTerm| {
            (
                term.id(),
                scope_id,
                source_disabled,
                integer_shadowed,
                resolve_reads,
                preserve(term),
            )
        };
        let get = |term: &KernelTerm| {
            local
                .borrow()
                .get(&term.id())
                .cloned()
                .or_else(|| shared_cache.borrow().get(&key(term)).cloned())
                .or_else(|| {
                    cacheable
                        .then(|| {
                            COMPARISON_OPERANDS
                                .with(|cache| cache.borrow().get(&term.id()).cloned())
                        })
                        .flatten()
                })
        };
        let mut sources = HashMap::<MachineIntegerType, KernelTerm>::new();
        let mut opaque_sources = self.bitvector.map(|(from, _)| {
            super::super::machine_source_match::MachineSourceMatcher::new(
                MachineOperandView::Shared(from),
            )
        });
        let mut replacements = HashMap::<MachineIntegerType, KernelTerm>::new();
        let mut guards = HashMap::<u64, (Option<bool>, KernelTerm, bool)>::new();
        let mut pending = vec![(root.clone(), false)];
        while let Some((term, finish)) = pending.pop() {
            self.visit();
            if self.checked_work_exhausted() {
                return None;
            }
            let KernelType::Program(ty) = term.ty() else {
                return None;
            };
            let format = MachineIntegerType::from_program_type(*ty)?;
            if get(&term).is_some() {
                continue;
            }
            if self.conditions.is_some()
                && !self.comparison_arithmetic
                && self.bitvector.is_none()
                && self.integer_exact.is_none()
                && self.integer_variables.is_none()
                && self.typed_variables.is_none()
                && !self.resolve_registered_loads
                && self.scope.program_values.is_empty()
                && self.scope.integer.is_empty()
                && self.scope.algebraic.is_empty()
                && !term.has_conditional_machine_rewrites()
            {
                local.borrow_mut().insert(term.id(), term.clone());
                continue;
            }
            // Exact machine replacement precedes descent, as in `bits`.
            // Import each selected source/replacement once per interpretation,
            // rather than rebuilding it at every shared occurrence.
            if !self.source_disabled
                && let Some((from, to)) = self.bitvector
                && let source_view = MachineOperandView::Shared(from)
                && !source_view
                    .variable()
                    .is_some_and(|variable| self.scope.program_values.contains_key(variable))
            {
                let source = sources
                    .entry(format)
                    .or_insert_with(|| from.with_machine_observation_type(format));
                let mut matches = *source == term;
                if !matches
                    && root.has_machine_conversions()
                    && (source.has_machine_matches()
                        || (matches!(term.node(), KernelTermNode::IntegerToMachine { .. })
                            && source_view.integer_conversion().is_some())
                        || (matches!(term.node(), KernelTermNode::BoolCast { .. })
                            && source_view.boolean_conversion().is_some())
                        || from.has_machine_conversions())
                {
                    let Some(found) = opaque_sources
                        .as_mut()
                        .expect("selected source")
                        .matches(format, &term)
                    else {
                        self.integer_work_exhausted = true;
                        return None;
                    };
                    matches = found;
                }
                if matches {
                    let replacement = replacements
                        .entry(format)
                        .or_insert_with(|| self.bit_replacement_operand(format, to))
                        .clone();
                    if crate::instrumentation::deadline_exceeded_with_work(0) {
                        self.integer_work_exhausted = true;
                        return None;
                    }
                    self.changed = true;
                    local.borrow_mut().insert(term.id(), replacement);
                    continue;
                }
            }
            if !finish && let KernelTermNode::If { arguments } = term.node() {
                let original = crate::kernel::StoredConditionTerm::from_root(arguments[0].clone())?;
                let preserve = self.preserves_machine_conditional(&original);
                let condition = self.rewrite_conditional_guard(&original, preserve);
                let unchanged = condition
                    .producer_view()
                    .syntax_equal(original.operand_view());
                // A changed guard selects its arm as lowering does for the
                // written conditional, as `bits` does for the old tree.
                let truth = if preserve {
                    None
                } else {
                    condition.operand_view().constant().or_else(|| {
                        (!unchanged)
                            .then(|| crate::kernel::spec::logical_spec_if_arm(&condition))
                            .flatten()
                    })
                };
                let guard = if unchanged {
                    arguments[0].clone()
                } else {
                    KernelTermImport::default().stored_condition(&condition)
                };
                // Substitution can replace a variable by shared arithmetic
                // or a literal. Rebuild that changed guard as lowering
                // builds a written guard comparison, so the guard lowers
                // back from its spelling: a native comparison stays native
                // whatever its operands now hold.
                let guard = if guard != arguments[0] && !preserve {
                    if let KernelTermNode::BoolCompare {
                        format,
                        relation,
                        arguments,
                    } = guard.node()
                    {
                        crate::kernel::machine_integer::comparison::stored_logical_comparison(
                            *format,
                            *relation,
                            arguments.each_ref().map(MachineOperandView::Shared),
                            true,
                        )
                        .kernel_operand()
                    } else {
                        guard
                    }
                } else {
                    guard
                };
                guards.insert(term.id(), (truth, guard, preserve));
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::If { arguments } => match guards.get(&term.id()) {
                    Some((Some(value), _, false)) => {
                        vec![arguments[if *value { 1 } else { 2 }].clone()]
                    }
                    _ => arguments[1..].to_vec(),
                },
                KernelTermNode::Call { arguments, .. } => arguments
                    .iter()
                    .filter(|arg| {
                        arg.is_shared_machine_operand() && arg.written_argument().is_none()
                    })
                    .cloned()
                    .collect(),
                KernelTermNode::MachineWordCall { arguments, .. } => arguments.clone(),
                KernelTermNode::MachineBinary { arguments, .. } => arguments.to_vec(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand.clone()],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term.clone(), true));
                pending.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            if !self.source_variables_reserved
                && matches!(
                    term.node(),
                    KernelTermNode::IntegerToMachine { .. } | KernelTermNode::BoolCast { .. }
                )
            {
                let mut variables = self.new_carrier_variables();
                collect_machine_operand_carriers(&term, &mut variables);
                self.reserve_source_variables(variables);
                if self.checked_work_exhausted() {
                    return None;
                }
            }
            let value = match term.node() {
                KernelTermNode::Match(matched) if preserve(&term) => self
                    .retained_match_in(matched)
                    .ok()?
                    .into_term()
                    .with_machine_observation_type(format),
                KernelTermNode::Match(matched) => self
                    .rewrite_retained_match_value_in(matched, false)?
                    .with_machine_observation_type(format),
                KernelTermNode::Fold(fold) => self
                    .retained_fold_in(fold)
                    .ok()?
                    .into_term()
                    .with_machine_observation_type(format),
                KernelTermNode::If { arguments } => {
                    let (condition, guard, preserve) =
                        guards.remove(&term.id()).expect("visited guard");
                    if !preserve && let Some(value) = condition {
                        get(&arguments[if value { 1 } else { 2 }])?
                    } else {
                        let left = get(&arguments[1])?;
                        let right = get(&arguments[2])?;
                        if !preserve && crate::kernel::shared_machine_syntax_equal(&left, &right) {
                            left
                        } else {
                            KernelTerm::machine_if_shared(format, [guard, left, right])
                        }
                    }
                }
                KernelTermNode::Variable(variable) => {
                    self.rewrite_machine_variable(&term, *variable, format)?
                }
                KernelTermNode::MemoryLoad { .. } | KernelTermNode::IntegerAddress { .. } => {
                    let view = MachineOperandView::Shared(&term);
                    // Keep the scoped source carrier and reserved-name checks
                    // that used to run when this leaf crossed into bits().
                    if !self.source_variables_reserved {
                        let mut variables = self.new_carrier_variables();
                        collect_numeric_carriers(std::slice::from_ref(&term), &mut variables);
                        self.reserve_source_variables(variables);
                    }
                    self.visit();
                    if self.checked_work_exhausted() {
                        return None;
                    }
                    if let Some(replacement) = self.comparison_read_replacement(view) {
                        self.changed = true;
                        KernelTerm::retained_machine_operand(format, replacement.operand_view())
                    } else if let Some((from, to)) = self.bitvector
                        && !self.source_disabled
                        && self.matches_read_or_address_source(view, from)
                    {
                        self.changed = true;
                        self.bit_replacement_operand(format, to)
                    } else if view.read_kind().is_some() {
                        self.rewrite_scalar_read(view)
                            .map_or_else(|| term.clone(), |read| read.operand(format))
                    } else {
                        self.rewrite_integer_address(view, format)
                    }
                }
                KernelTermNode::FloatConvert {
                    source,
                    destination,
                    operand,
                } => {
                    let rewritten = self.float_root(FloatOperandView::from_shared(operand)?);
                    if self.checked_work_exhausted() {
                        return None;
                    }
                    KernelTerm::numeric_conversion_folded(*source, *destination, rewritten)
                        .ok()?
                        .with_machine_observation_type(format)
                }
                KernelTermNode::MachineWordCall { name, arguments } => {
                    let arguments = arguments.iter().map(get).collect::<Option<_>>()?;
                    KernelTerm::machine_word_call(format, name.clone(), arguments)
                }
                // A Click call root is rebuilt from its rewritten application,
                // so the new root carries its producer as the original did.
                KernelTermNode::Call { .. }
                    if let Some(application) = term.captured_machine_application() =>
                {
                    let rewritten = self.rewrite_application(application)?;
                    if rewritten.payload_id() == application.payload_id() {
                        term.clone()
                    } else {
                        let KernelType::Program(ty) = term.ty() else {
                            unreachable!("a Click call root has a program type")
                        };
                        let ty = MachineIntegerType::from_program_type(*ty)
                            .expect("a Click call root has a machine integer type");
                        KernelTermImport::click_call_root(ty, &rewritten)
                            .with_machine_observation_type(format)
                    }
                }
                // A call imported with written machine arguments retains no
                // application (`machine_call`): it is rebuilt over its
                // rewritten children, whose application identity keys it.
                KernelTermNode::Call { arguments, .. } => {
                    let mut rewritten = Vec::with_capacity(arguments.len());
                    for argument in arguments {
                        let child = if let Some(value) = get(argument) {
                            value
                        } else {
                            let original = self.fold_integer_bridge.argument(argument).ok()?;
                            let value = self.argument(&original);
                            if self.refusal_status().is_some() {
                                return None;
                            }
                            if value == original {
                                argument.clone()
                            } else {
                                KernelTermImport::default().boolean_call_operand(value)
                            }
                        };
                        rewritten.push(child);
                    }
                    term.with_call_arguments(rewritten)?
                }
                KernelTermNode::MachineLiteral(_) | KernelTermNode::ThreadHandle(_) => term.clone(),
                KernelTermNode::ApplicationCount(count) => {
                    KernelTerm::application_count(&self.rewrite_application(&count.application)?)
                        .with_machine_observation_type(format)
                }
                KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::WrittenMachine(_) => {
                    self.rewrite_retained_machine_input(&term, format)?
                }
                KernelTermNode::IntegerToMachine {
                    destination,
                    operand,
                } => {
                    let view = MachineOperandView::Shared(&term);
                    let (_, integer) = view.stored_integer_conversion()?;
                    let rewritten: SharedIntegerTerm = self.integer_shared(&integer).into();
                    let child = if rewritten == integer {
                        operand.clone()
                    } else {
                        KernelTermImport::default().integer(&rewritten)
                    };
                    // Converting an opaque observation is not a shared operand.
                    // Refuse it so callers never receive a non-shared root.
                    if child.has_opaque_observation_boundary() {
                        return None;
                    }
                    KernelTerm::integer_to_machine(*destination, child).ok()?
                }
                KernelTermNode::BoolCast { destination, .. } => {
                    let view = MachineOperandView::Shared(&term);
                    let (_, guard) = view.boolean_conversion()?;
                    let (rewritten, fold_literal) = self.rewrite_bool_cast_operand(&guard);
                    if fold_literal && let Some(literal) = rewritten.operand_view().constant() {
                        KernelTerm::machine_word(*destination, u128::from(literal))
                    } else {
                        KernelTerm::bool_cast(*destination, rewritten.kernel_operand()).ok()?
                    }
                }
                KernelTermNode::MachineBinary {
                    format: operation_format,
                    operator,
                    arguments,
                } => {
                    let [left, right] = arguments
                        .each_ref()
                        .map(|arg| get(arg).expect("visited operand"));
                    if let Some(folded) = wide_bitwise(*operation_format, *operator, &left, &right)
                    {
                        folded
                    } else if self.comparison_arithmetic {
                        comparison_binary(*operation_format, *operator, left, right)
                    } else if self.conditions.is_some()
                        && let Some(folded) =
                            selected_literal_binary(*operation_format, *operator, &left, &right)
                    {
                        // The comparison may read an unsigned operation as a
                        // signed word. The folded word keeps the operation's
                        // spelling, as a written literal does, read at `format`.
                        folded.with_machine_observation_type(format)
                    } else if let Some(folded) = KernelTerm::literal_machine_binary(
                        *operation_format,
                        *operator,
                        &left,
                        &right,
                    ) {
                        // Lowering folds an operation on two written literals.
                        folded
                    } else {
                        // The native 32-bit operators restyle only 32-bit literals.
                        // A differently sized shift count keeps its original producer.
                        let arguments = [left, right].map(|child| {
                            if matches!(
                                operation_format,
                                MachineIntegerType::Int32 | MachineIntegerType::UInt32
                            ) && let Some(bits) =
                                child.machine_literal().and_then(|a| a.word32())
                            {
                                KernelTerm::machine_word(*operation_format, u128::from(bits))
                            } else {
                                child
                            }
                        });
                        let [left, right] = arguments;
                        if matches!(
                            operation_format,
                            MachineIntegerType::Int32 | MachineIntegerType::UInt32
                        ) && *operator == MachineBinaryOp::BitwiseXor
                        {
                            KernelTerm::checked_word32_xor(*operation_format, left, right)
                        } else {
                            KernelTerm::machine_binary_shared(
                                *operation_format,
                                *operator,
                                [left, right],
                            )
                        }
                    }
                }
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => {
                    let operand = get(operand).expect("visited operand");
                    let operand = if self.comparison_arithmetic
                        && matches!(
                            format,
                            MachineIntegerType::Int32 | MachineIntegerType::UInt32
                        )
                        && let Some((spelling, bits)) =
                            MachineOperandView::Shared(&operand).written_literal_bits()
                    {
                        // The comparison spelling of an unsigned 32-bit
                        // constant under a unary operator is the signed word.
                        let written = if spelling == MachineIntegerType::UInt32 {
                            MachineIntegerType::Int32
                        } else {
                            spelling
                        };
                        KernelTerm::written_machine_literal(written, bits)
                            .with_machine_observation_type(*format)
                    } else {
                        operand
                    };
                    KernelTerm::machine_unary_shared(*format, *operator, operand)
                }
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => {
                    let operand = get(operand).expect("visited operand");
                    if self.integer_exact.is_some() {
                        KernelTerm::machine_cast_shared(*encoding, *source, *destination, operand)
                    } else if *encoding == MachineCastSpelling::Generic {
                        self.widened_narrowed_shared_carrier(
                            match term.node() {
                                KernelTermNode::MachineCast { operand, .. } => operand,
                                _ => unreachable!(),
                            },
                            &operand,
                            *source,
                            *destination,
                        )
                        .unwrap_or_else(|| {
                            operand
                                .checking_machine_cast_preserving_sign_pairs(*source, *destination)
                        })
                    } else if encoding.unary(*source, *destination).is_width_conversion() {
                        operand.checking_legacy_machine_conversion(*source, *destination)
                    } else {
                        KernelTerm::machine_cast_shared(*encoding, *source, *destination, operand)
                    }
                }
                _ => return None,
            }
            .with_machine_observation_type(format);
            let value = self.reduce_shared_remainder(value);
            if crate::instrumentation::deadline_exceeded_with_work(0) {
                self.integer_work_exhausted = true;
            }
            if self.refusal().is_some() {
                return None;
            }
            local.borrow_mut().insert(term.id(), value.clone());
            shared_cache.borrow_mut().insert(key(&term), value.clone());
            if cacheable {
                COMPARISON_OPERANDS.with(|cache| cache.borrow_mut().insert(term.id(), value));
            }
        }
        get(root)
    }

    /// A numeric observation can share a key with a different producer.
    /// Always traverse the selected input and keep it on an unchanged walk.
    fn rewrite_retained_machine_input(
        &mut self,
        term: &KernelTerm,
        format: MachineIntegerType,
    ) -> Option<KernelTerm> {
        let rebuild =
            |name, arguments| KernelTerm::rebuilt_machine_word_call(format, name, arguments);
        let slot = match term.node() {
            KernelTermNode::MachineObservationInput { observation, .. } => {
                if let Some((name, slots)) = observation.written_call_parts() {
                    return self.replay_written_call(term, name, slots, rebuild);
                }
                if let Some(slot) = observation.written_slot() {
                    slot
                } else if let Some(application) = observation.captured_machine_application() {
                    let rewritten = self.rewrite_application(application)?;
                    return Some(if rewritten.payload_id() == application.payload_id() {
                        term.clone()
                    } else {
                        KernelTermImport::for_exact_field_inputs().machine_call(format, &rewritten)
                    });
                } else {
                    let producer = observation
                        .written_root()
                        .expect("shared or selected observation");
                    let rewritten = self.shared_machine_operand(producer)?;
                    return Some(if rewritten == *producer {
                        term.clone()
                    } else {
                        rewritten.with_machine_observation_type(format)
                    });
                }
            }
            node => {
                if let Some((name, slots)) = node.written_word_slots() {
                    return self.replay_written_call(term, name, slots, rebuild);
                }
                node.written_word_slot()
                    .expect("single written machine input")
            }
        };
        let producer = match slot {
            // An owned 128-bit read opened for storage would return this
            // same slot. Walk the selected cell descriptor directly.
            WrittenWordSlot::Read(read, _) => read.producer(format),
            WrittenWordSlot::Float(root) => {
                let result = self.float_root(FloatOperandView::Shared(root));
                if self.refusal_status().is_some() {
                    return None;
                }
                return Some(if result == *root {
                    term.clone()
                } else {
                    WrittenWordSlot::Float(result).opened(format)
                });
            }
            WrittenWordSlot::Call(call) => {
                let (name, slots) = call.parts();
                return self.replay_written_call(term, name, slots, rebuild);
            }
            WrittenWordSlot::Leaf(..)
            | WrittenWordSlot::Address(..)
            | WrittenWordSlot::IntegerConversion(..)
            | WrittenWordSlot::Compound(..)
            | WrittenWordSlot::BoolCast(..)
            | WrittenWordSlot::MixedCall(..)
            | WrittenWordSlot::Produced(..) => slot.opened(format),
        };
        let rewritten = self
            .shared_machine_operand(&producer)?
            .with_machine_observation_type(format);
        Some(if producer == rewritten {
            term.clone()
        } else {
            rewritten
        })
    }

    fn replay_mixed_slot(&mut self, slot: &ApplicationSlot, changed: &mut bool) -> ApplicationSlot {
        if let ApplicationSlot::Scalar { producer, .. } = slot
            && !producer.is_pointer_integer()
        {
            let root = producer
                .written_operand_root()
                .expect("boxed numeric operand");
            let replacement = if let Some(float) = FloatOperandView::from_shared(root) {
                let rewritten = self.float_root(float);
                (rewritten != *root).then(|| float.format().retain(rewritten))
            } else {
                let format = MachineIntegerType::from_program_type(producer.program_type())
                    .expect("boxed machine integer");
                self.rewritten_machine_value(format, root)
            };
            return match replacement {
                Some(value) => {
                    *changed = true;
                    ApplicationSlot::new(PureFunctionArgument::Value(value))
                }
                None => ApplicationSlot::Scalar {
                    producer: producer.clone(),
                    output: Default::default(),
                },
            };
        }
        // A pointer-sized integer rewrites both its pointer and its
        // numeric value. Other descriptors are already stored in place.
        let original = slot.written();
        let rewritten = self.argument(original);
        *changed |= rewritten != *original;
        ApplicationSlot::new(rewritten)
    }

    /// Replay one retained input at its own width. Both opaque float
    /// operands and call arguments keep their original payload on a no-op.
    pub(super) fn replay_word_argument(
        &mut self,
        input: &WrittenWordSlot,
        changed: &mut bool,
    ) -> Option<WrittenWordSlot> {
        if let WrittenWordSlot::MixedCall(call) = input {
            let (_, slots) = call.parts();
            let mut arguments = Vec::with_capacity(slots.len());
            for slot in slots {
                if self.refusal_status().is_some() {
                    return None;
                }
                arguments.push(self.replay_mixed_slot(slot, changed));
            }
            if self.refusal_status().is_some() {
                return None;
            }
            return Some(WrittenWordSlot::MixedCall(call.with_slots(arguments)));
        }
        if let WrittenWordSlot::Float(root) = input {
            let result = self.float_root(FloatOperandView::Shared(root));
            if self.refusal_status().is_some() {
                return None;
            }
            *changed |= result != *root;
            return Some(WrittenWordSlot::Float(result));
        }
        // An unsized call never lends its result width to an argument.
        let root = match input {
            WrittenWordSlot::Leaf(leaf, _) => {
                let (_, MachineOperandView::Shared(root)) = leaf.argument() else {
                    unreachable!("a retained leaf owns its root")
                };
                root.clone()
            }
            WrittenWordSlot::Read(read, _)
                if let Some(format) = read.written_read_parts().2.written_integer_format() =>
            {
                read.producer(format)
            }
            WrittenWordSlot::Read(read, _) => {
                use crate::kernel::eval::RewrittenScalarRead;
                self.visit();
                let result = self.rewrite_non_integer_read(read.written_read_parts());
                if self.refusal_status().is_some() {
                    return None;
                }
                *changed |= result.is_some();
                return Some(match result {
                    None => WrittenWordSlot::Read(read.clone(), Default::default()),
                    Some(RewrittenScalarRead::Cell(cell, kind)) => {
                        WrittenWordSlot::Read(cell.written_read(kind), Default::default())
                    }
                    Some(RewrittenScalarRead::Producer(root)) => WrittenWordSlot::Float(root),
                    Some(RewrittenScalarRead::Value(_)) => {
                        unreachable!("non-integer cell decoder returns a root")
                    }
                });
            }
            WrittenWordSlot::IntegerConversion(_, format, _)
            | WrittenWordSlot::BoolCast(format, _, _) => input.opened(*format),
            WrittenWordSlot::Address(..) => input.opened(MachineIntegerType::UInt64),
            WrittenWordSlot::Produced(producer) => producer.operand_root().clone(),
            WrittenWordSlot::Compound(expression) => expression.argument_root(),
            WrittenWordSlot::Call(_)
            | WrittenWordSlot::MixedCall(_)
            | WrittenWordSlot::Float(_) => unreachable!("handled before integer arguments"),
        };
        let rewritten = self.shared_machine_operand(&root)?;
        *changed |= rewritten != root;
        // If a sibling changes, the unchanged read or boxed value
        // still selects its own producer, including its payload.
        Some(match input {
            WrittenWordSlot::Read(read, _) if rewritten == root => {
                WrittenWordSlot::Read(read.clone(), Default::default())
            }
            WrittenWordSlot::Compound(expression) if rewritten == root => {
                WrittenWordSlot::Compound(expression.clone())
            }
            WrittenWordSlot::Produced(producer) if rewritten == root => producer.clone().into(),
            _ => WrittenWordSlot::rewritten_argument(rewritten)?,
        })
    }

    pub(super) fn replay_written_call(
        &mut self,
        term: &KernelTerm,
        name: &str,
        slots: &[WrittenWordSlot],
        rebuild: impl FnOnce(String, Vec<WrittenWordSlot>) -> KernelTerm,
    ) -> Option<KernelTerm> {
        if !self.source_variables_reserved {
            let mut variables = self.new_carrier_variables();
            if variables.visit() {
                for slot in slots {
                    collect_written_word_carriers(slot, &mut variables);
                    if variables.exhausted() {
                        break;
                    }
                }
            }
            self.reserve_source_variables(variables);
        }
        if self.checked_work_exhausted() {
            return None;
        }
        self.visit();
        // A word-only source can be a typed application or a retained
        // signature. Neither form lends its result width to its arguments.
        let source = self.bitvector.filter(|_| !self.source_disabled);
        let word_source = source.and_then(|(from, to)| {
            let producer = from.retained_observation_producer();
            let key = match producer.node() {
                KernelTermNode::MachineWordCall { .. } => producer.scalar_storage_key(),
                KernelTermNode::MachineObservationInput { observation, .. } => {
                    let (name, slots) = observation.written_call_parts()?;
                    ScalarStorageKey::for_written_call(name, slots)
                }
                node => {
                    node.written_word_slots()?;
                    producer.scalar_storage_key()
                }
            };
            Some((key, to))
        });
        let mixed_source = source.and_then(|(from, to)| {
            let producer = from.retained_observation_producer();
            let identity = match producer.node() {
                KernelTermNode::Call { .. } => producer.machine_call_identity()?,
                KernelTermNode::MachineObservationInput { observation, .. } => {
                    observation.captured_machine_application()?.identity()
                }
                node => {
                    let WrittenWordSlot::MixedCall(call) = node.written_word_slot()? else {
                        return None;
                    };
                    let (name, slots) = call.parts();
                    SharedPureApplication::identity_for_written_slots(name, slots)
                }
            };
            Some((identity, to))
        });
        // Keep the original child keys alongside the input iterators. Rebuilding
        // a key at every possible hit would revisit long equal-name prefixes.
        let candidate = word_source
            .as_ref()
            .map(|_| ScalarStorageKey::for_written_call(name, slots));
        if self.checked_work_exhausted() {
            return None;
        }
        if let (Some((from, to)), Some(key)) = (&word_source, &candidate)
            && from == key
        {
            self.changed = true;
            let KernelType::Program(ty) = term.ty() else {
                unreachable!("numeric call")
            };
            return if let Some(format) = MachineIntegerType::from_program_type(*ty) {
                Some(self.bit_replacement_operand(format, to))
            } else {
                KernelTerm::opaque_float_replacement(KernelFloatType::from_program_type(*ty)?, to)
            };
        }
        let mut changed = false;
        let mut calls = vec![(
            name,
            slots.iter().enumerate(),
            candidate.as_ref(),
            Vec::new(),
        )];
        loop {
            if self.checked_work_exhausted() {
                return None;
            }
            let (_, inputs, key, outputs) = calls.last_mut().expect("written call");
            if let Some((index, input)) = inputs.next() {
                if let WrittenWordSlot::Call(call) = input {
                    let (name, slots) = call.parts();
                    self.visit();
                    let child = key.map(|k| &k.word_call_arguments()[index]);
                    if let (Some((from, to)), Some(key)) = (&word_source, child)
                        && from == key
                    {
                        self.changed = true;
                        changed = true;
                        outputs.push(WrittenWordSlot::rewritten_argument((*to).clone())?);
                        continue;
                    }
                    calls.push((name, slots.iter().enumerate(), child, Vec::new()));
                    continue;
                }
                if let WrittenWordSlot::MixedCall(call) = input {
                    self.visit();
                    let (name, slots) = call.parts();
                    if let Some((from, to)) = &mixed_source
                        && *from == SharedPureApplication::identity_for_written_slots(name, slots)
                    {
                        self.changed = true;
                        changed = true;
                        outputs.push(WrittenWordSlot::rewritten_argument((*to).clone())?);
                        continue;
                    }
                }
                outputs.push(self.replay_word_argument(input, &mut changed)?);
                continue;
            }
            let (name, _, _, outputs) = calls.pop().expect("finished written call");
            // A nested signature supplies its own widths. A top-level
            // opaque float, unlike a machine word, was already rejected
            // by the float importer for this destination.
            if (!calls.is_empty() || FloatOperandView::from_shared(term).is_none())
                && let [operand] = outputs.as_slice()
                && let Some(WrittenMachineLeaf::Literal(carrier, bits)) = operand.written_leaf()
                && let Some((format, bits)) =
                    crate::kernel::primitives::float_conversion::folded_word_conversion(
                        name, carrier, bits,
                    )
            {
                let literal = KernelTerm::machine_word(format, bits);
                let Some((_, _, _, parent)) = calls.last_mut() else {
                    let KernelType::Program(ty) = term.ty() else {
                        unreachable!("machine call")
                    };
                    return Some(literal.with_machine_observation_type(
                        MachineIntegerType::from_program_type(*ty)?,
                    ));
                };
                changed = true;
                parent.push(WrittenWordSlot::rewritten_argument(literal)?);
                continue;
            }
            if let Some((_, _, _, parent)) = calls.last_mut() {
                parent.push(WrittenWordSlot::untyped_call(name.into(), outputs));
                continue;
            }
            return Some(if changed {
                rebuild(name.into(), outputs)
            } else {
                term.clone()
            });
        }
    }
}

impl TermRewrite<'_> {
    fn shared_guard_holds(&self, guard: &StoredConditionTerm) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        self.exact_guard_value(guard) == Some(true)
            || self.cited_comparison_context.is_some_and(|context| {
                context.selected_stored_comparison_value(guard) == Some(true)
            })
            || folded_stored_machine_condition(guard.clone())
                .producer_view()
                .constant()
                == Some(true)
    }

    fn widened_narrowed_shared_carrier(
        &mut self,
        original: &KernelTerm,
        rewritten: &KernelTerm,
        source: MachineIntegerType,
        destination: MachineIntegerType,
    ) -> Option<KernelTerm> {
        if (self.conditions.is_none() && self.collected_conditions.is_none())
            || !crate::kernel::is_narrow_widening32(source, destination)
        {
            return None;
        }
        let (MachineCastSpelling::Generic, original_source, original_destination, original) =
            MachineOperandView::Shared(original).cast()?
        else {
            return None;
        };
        let (MachineCastSpelling::Generic, rewritten_source, rewritten_destination, rewritten) =
            MachineOperandView::Shared(rewritten).cast()?
        else {
            return None;
        };
        if original_source != rewritten_source
            || original_destination != source
            || rewritten_destination != source
        {
            return None;
        }
        let MachineOperandView::Shared(original) = original else {
            unreachable!()
        };
        let MachineOperandView::Shared(rewritten) = rewritten else {
            unreachable!()
        };
        let (original_bounds, _) =
            shared_narrowed_cast_identity(original, original_source, source)?;
        let (bounds, carrier) = shared_narrowed_cast_identity(rewritten, rewritten_source, source)?;
        if let Some(collected) = &mut self.collected_conditions {
            collected.extend(original_bounds.into_iter().flatten());
            collected.extend(bounds.into_iter().flatten());
            return None;
        }
        self.conditions?;
        bounds
            .iter()
            .zip(&original_bounds)
            .all(|(a, b)| {
                a.iter()
                    .chain(b)
                    .any(|guard| self.shared_guard_holds(guard))
            })
            .then_some(carrier)
    }

    fn reduce_shared_remainder(&mut self, value: KernelTerm) -> KernelTerm {
        if self.conditions.is_none() && self.collected_conditions.is_none() {
            return value;
        }
        let Some((guards, replacement)) = shared_remainder_rewrite(&value) else {
            return value;
        };
        if let Some(collected) = &mut self.collected_conditions {
            collected.extend(guards.iter().cloned());
        }
        if self.conditions.is_some() && guards.iter().all(|guard| self.shared_guard_holds(guard)) {
            replacement
        } else {
            value
        }
    }
}

fn shared_narrowed_cast_identity(
    value: &KernelTerm,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> Option<(Vec<Vec<StoredConditionTerm>>, KernelTerm)> {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use MachineIntegerType as T;
    use MachineOperandView as V;
    if V::Shared(value).written_literal_bits().is_some() {
        let (bounds, carrier) = crate::kernel::assumptions::narrowed_cast_identity(
            V::Shared(value),
            source,
            destination,
        )?;
        return Some((
            bounds.into_iter().map(|b| b.conditions).collect(),
            carrier.with_machine_observation_type(T::Int32),
        ));
    }
    let bits = destination.format().bits();
    let source_bits = source.format().bits();
    if !matches!(bits, 8 | 16) || destination.format().contains(source.format()) || source_bits > 64
    {
        return None;
    }
    let (lo, hi) = if destination.format().is_signed() {
        (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
    } else {
        (0, (1i64 << bits) - 1)
    };
    let source_signed = source.format().is_signed();
    let needs_lower = source_signed && -(1i128 << (source_bits - 1)) < i128::from(lo);
    let max = if source_signed {
        (1i128 << (source_bits - 1)) - 1
    } else {
        (1i128 << source_bits) - 1
    };
    let value = if source_bits < 32 {
        value.checking_machine_cast_preserving_sign_pairs(source, T::Int32)
    } else {
        value.clone()
    };
    let compare = |format, relation, bound: i64| {
        // The narrow guard uses the signed spelling for both word32 orders.
        let written = if format == T::UInt32 {
            T::Int32
        } else {
            format
        };
        let bound =
            KernelTerm::machine_word(written, bound as u128).with_machine_observation_type(format);
        condition_for_operand_views(format, relation, [V::Shared(&value), V::Shared(&bound)])
    };
    let format = match source {
        T::Int8 | T::UInt8 | T::Int16 | T::UInt16 => T::Int32,
        _ => source,
    };
    let mut bounds = Vec::new();
    if needs_lower {
        bounds.push(vec![compare(format, CompareRelation::GreaterEqual, lo)]);
    }
    if max > i128::from(hi) {
        let mut upper = vec![compare(format, CompareRelation::LessEqual, hi)];
        if matches!(source, T::UInt8 | T::UInt16) {
            upper.push(compare(T::UInt32, CompareRelation::LessEqual, hi));
        }
        bounds.push(upper);
    }
    let carrier = if source_bits == 64 {
        value.checking_legacy_machine_conversion(source, T::UInt32)
    } else {
        value
    };
    Some((bounds, carrier))
}

fn shared_remainder_rewrite(value: &KernelTerm) -> Option<(Vec<StoredConditionTerm>, KernelTerm)> {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use MachineBinaryOp as O;
    use MachineIntegerType as T;
    use MachineOperandView as V;
    let KernelTermNode::MachineBinary {
        format,
        operator: O::Remainder,
        arguments: [n, d],
    } = value.node()
    else {
        return None;
    };
    let compare = |ty, relation, a: &KernelTerm, b: &KernelTerm| {
        let condition = condition_for_operand_views(ty, relation, [V::Shared(a), V::Shared(b)]);
        crate::kernel::assumptions::observation_comparisons::constant_observation_value(
            condition.producer_view(),
        )
        .map(StoredConditionTerm::constant)
        .unwrap_or(condition)
    };
    if *format == T::UInt64 {
        let divisor = V::Shared(d).uint64_constant();
        if divisor == Some(1) {
            return Some((vec![], constant(*format, 0)));
        }
        if divisor.is_some_and(|d| d != 0)
            && let Some([original, tail]) = binary(n, *format, O::Subtract)
        {
            if let Some([tail_original, tail_d]) = binary(tail, *format, O::Remainder)
                && original == tail_original
                && d == tail_d
            {
                return Some((vec![], constant(*format, 0)));
            }
            if tail == d {
                return Some((
                    vec![compare(*format, CompareRelation::LessEqual, d, original)],
                    comparison_binary(*format, O::Remainder, original.clone(), d.clone()),
                ));
            }
        }
        return Some((
            vec![compare(*format, CompareRelation::LessThan, n, d)],
            n.clone(),
        ));
    }
    if *format != T::Int32 {
        return None;
    }
    let divisor = word(d)? as i32;
    if divisor == 1 {
        return Some((vec![], constant(*format, 0)));
    }
    if divisor <= 0 {
        return None;
    }
    let low = match n.node() {
        KernelTermNode::MachineCast {
            encoding: MachineCastSpelling::Generic,
            source: T::UInt32,
            destination: T::Int32,
            operand,
        } => operand,
        _ => n,
    };
    if let KernelTermNode::MachineCast {
        encoding: MachineCastSpelling::UInt32From64,
        operand: wide,
        ..
    } = low.node()
        && let Some([original, tail]) = binary(wide, T::UInt64, O::Subtract)
        && let Some([other_original, other_d]) = binary(tail, T::UInt64, O::Remainder)
        && original == other_original
        && V::Shared(other_d).uint64_constant() == Some(divisor as u64)
    {
        return Some((
            vec![compare(
                T::UInt64,
                CompareRelation::LessEqual,
                original,
                &constant(T::UInt64, i32::MAX as u32),
            )],
            constant(*format, 0),
        ));
    }
    if let Some([original, step]) = binary(n, T::Int32, O::Subtract)
        && step == d
    {
        return Some((
            vec![compare(*format, CompareRelation::LessEqual, d, original)],
            comparison_binary(*format, O::Remainder, original.clone(), d.clone()),
        ));
    }
    Some((
        vec![
            compare(
                *format,
                CompareRelation::LessEqual,
                &constant(*format, 0),
                n,
            ),
            compare(*format, CompareRelation::LessThan, n, d),
        ],
        n.clone(),
    ))
}

#[cfg(test)]
fn imported(format: MachineIntegerType, value: OldMachineTerm) -> KernelTerm {
    KernelTermImport::default()
        .machine_arithmetic(format, &value)
        .expect("machine arithmetic result")
}
fn constant(format: MachineIntegerType, value: u32) -> KernelTerm {
    KernelTerm::machine_word(format, value.into())
}
fn word(term: &KernelTerm) -> Option<u32> {
    MachineOperandView::Shared(term).written_word32()
}
pub(super) fn binary(
    term: &KernelTerm,
    format: MachineIntegerType,
    op: MachineBinaryOp,
) -> Option<&[KernelTerm; 2]> {
    match term.node() {
        KernelTermNode::MachineBinary {
            format: found,
            operator,
            arguments,
        } if *found == format && *operator == op => Some(arguments),
        _ => None,
    }
}
/// The two literal children selected by conditional rewriting follow the
/// native checking constructor, including the spelling of refused operations.
fn selected_literal_binary(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &KernelTerm,
    right: &KernelTerm,
) -> Option<KernelTerm> {
    use MachineIntegerType as T;
    let a = left.machine_literal()?;
    let b = right.machine_literal()?;
    if matches!(format, T::Int64 | T::UInt64) {
        return Some(KernelTerm::checked_wide_literal_binary(
            format,
            op,
            (left, &a),
            (right, &b),
        ));
    }
    if matches!(format, T::Int32 | T::UInt32) {
        return Some(KernelTerm::checked_word32_literal_binary(
            format,
            op,
            (left, &a),
            (right, &b),
        ));
    }
    if let Some(bits) = a.logical_result(format, op, &b) {
        return Some(KernelTerm::machine_word(format, bits));
    }
    Some(KernelTerm::machine_binary_shared(
        format,
        op,
        [left.clone(), right.clone()],
    ))
}

/// A wide bitwise node rebuilt after substitution takes the constant folds its
/// lowering applies, so `(x | 1) & ~1` reaches the term lowering builds for
/// the same surface form, `x & ~1`. The folds read only term structure.
fn wide_bitwise(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &KernelTerm,
    right: &KernelTerm,
) -> Option<KernelTerm> {
    (matches!(
        format,
        MachineIntegerType::Int64 | MachineIntegerType::UInt64
    ) && matches!(op, MachineBinaryOp::BitwiseAnd | MachineBinaryOp::BitwiseOr))
    .then(|| {
        crate::kernel::proof::equality_rewrite::shared::binary(
            format,
            op,
            left.clone(),
            right.clone(),
        )
    })
}

fn comparison_binary(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let key = (format, op, left.id(), right.id());
    if crate::instrumentation::deadline_exceeded_with_work(1) {
        return KernelTerm::machine_binary_shared(format, op, [left, right]);
    }
    if let Some(result) = BINARY_RESULTS.with(|cache| cache.borrow().get(&key).cloned()) {
        return result;
    }
    let result = comparison_binary_uncached(format, op, left, right);
    if !crate::instrumentation::deadline_exceeded_with_work(0) {
        BINARY_RESULTS.with(|cache| cache.borrow_mut().insert(key, result.clone()));
    }
    result
}

fn comparison_binary_uncached(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    use MachineBinaryOp as O;
    use MachineIntegerType as T;
    let word32 = matches!(format, T::Int32 | T::UInt32);
    let restyle = |term: KernelTerm| {
        if word32
            && let Some((written @ (T::Int32 | T::UInt32), bits)) =
                MachineOperandView::Shared(&term).written_literal_bits()
            && written != format
        {
            KernelTerm::machine_word(format, u128::from(bits as u32))
        } else {
            term.with_machine_observation_type(format)
        }
    };
    let left = restyle(left);
    let right = if op.is_shift() { right } else { restyle(right) };
    let raw = |left, right| KernelTerm::machine_binary_shared(format, op, [left, right]);
    if op == O::Subtract && left == right {
        return constant(format, 0);
    }
    if word32 && op == O::BitwiseXor {
        return KernelTerm::checked_word32_xor(format, left, right);
    }
    if !matches!(
        op,
        O::Add
            | O::Subtract
            | O::Multiply
            | O::Divide
            | O::Remainder
            | O::ShiftLeft
            | O::ShiftRight
    ) {
        return raw(left, right);
    }
    if let (Some(a), Some(b)) = (left.machine_literal(), right.machine_literal()) {
        if matches!(format, T::Int64 | T::UInt64) {
            return KernelTerm::checked_wide_literal_binary(format, op, (&left, &a), (&right, &b));
        }
        if word32 && a.word32().is_some() && b.word32().is_some() {
            return match a.logical_result(format, op, &b) {
                Some(bits) => KernelTerm::machine_word(format, bits),
                None => raw(left, right),
            };
        }
        if word32 {
            return KernelTerm::checked_word32_literal_binary(
                format,
                op,
                (&left, &a),
                (&right, &b),
            );
        }
        return match a.logical_result(format, op, &b) {
            Some(bits) => KernelTerm::machine_word(format, bits),
            None => raw(left, right),
        };
    }
    if word32 {
        match op {
            O::Add => {
                for (a, b) in [(&left, &right), (&right, &left)] {
                    if let Some([base, taken]) = binary(b, format, O::Subtract)
                        && taken == a
                    {
                        return base.clone();
                    }
                    if let (Some([zero, taken]), Some([first, second])) =
                        (binary(a, format, O::Subtract), binary(b, format, O::Add))
                        && word(zero) == Some(0)
                    {
                        if taken == first {
                            return second.clone();
                        }
                        if taken == second {
                            return first.clone();
                        }
                    }
                }
                if word(&right) == Some(0) {
                    return left;
                }
                if word(&left) == Some(0) {
                    return right;
                }
            }
            O::Subtract => {
                if word(&right) == Some(0) {
                    return left;
                }
                let (a, b) = (
                    binary(&left, format, O::Add),
                    binary(&right, format, O::Add),
                );
                if let (Some([a0, a1]), Some([b0, b1])) = (a, b) {
                    for (x, rest, y, other) in [
                        (a0, a1, b0, b1),
                        (a0, a1, b1, b0),
                        (a1, a0, b0, b1),
                        (a1, a0, b1, b0),
                    ] {
                        if x == y {
                            return comparison_binary(format, op, rest.clone(), other.clone());
                        }
                    }
                }
                if let Some([a, b]) = a {
                    if *a == right {
                        return b.clone();
                    }
                    if *b == right {
                        return a.clone();
                    }
                }
                if let Some([a, b]) = b {
                    if left == *a {
                        return comparison_binary(format, op, constant(format, 0), b.clone());
                    }
                    if left == *b {
                        return comparison_binary(format, op, constant(format, 0), a.clone());
                    }
                }
            }
            O::Multiply => {
                if word(&right) == Some(1) {
                    return left;
                }
                if word(&left) == Some(1) {
                    return right;
                }
                if word(&left) == Some(0) || word(&right) == Some(0) {
                    return constant(format, 0);
                }
            }
            O::Divide if word(&right) == Some(1) => return left,
            O::ShiftRight if word(&right) == Some(0) => return left,
            O::ShiftLeft if format == T::UInt32 && word(&right) == Some(0) => return left,
            _ => {}
        }
    } else if matches!(format, T::Int64 | T::UInt64) {
        let numeric = |term: &KernelTerm| {
            MachineOperandView::Shared(term)
                .written_literal()
                .and_then(|value| value.constant_at(format))
                .and_then(|value| value.to_i128())
        };
        if op == O::Multiply {
            if numeric(&right) == Some(1) {
                return left;
            }
            if numeric(&left) == Some(1) {
                return right;
            }
            if numeric(&left) == Some(0) || numeric(&right) == Some(0) {
                return constant(format, 0);
            }
        }
        if format == T::UInt64 {
            if matches!(op, O::Add | O::Subtract) && numeric(&right) == Some(0) {
                return left;
            }
            if op == O::Add && numeric(&left) == Some(0) {
                return right;
            }
            let inverse = match op {
                O::Add => Some(O::Subtract),
                O::Subtract => Some(O::Add),
                _ => None,
            };
            if let Some(inverse) = inverse
                && let Some([base, taken]) = binary(&left, format, inverse)
                && numeric(&right).is_some()
                && numeric(&right) == numeric(taken)
            {
                return base.clone();
            }
        }
    }
    raw(left, right)
}

#[cfg(test)]
fn comparison_read_fixture(value: KernelTerm) -> (Variable, Variable) {
    use crate::kernel::test_terms::{
        int32_add, int32_literal, int32_value, int32_variable, scaled_int32_root,
    };
    let index = int32_variable(992201);
    let pointer = |value| {
        Address::new(
            AddressBase::Concrete("opaque-comparison".into()),
            scaled_int32_root(value, 4),
        )
    };
    let memory = crate::kernel::intern_memory(
        SymbolicMemory::new()
            .with_block("opaque-comparison", 64)
            .store(pointer(index.clone()), int32_value(value)),
    );
    let point = crate::kernel::ProgramPoint::starting_at(memory.memory());
    // Keep the addition explicit until comparison arithmetic selects the cell.
    let written = int32_add(index.clone(), int32_literal(0));
    let load = crate::kernel::eval::load_variable_for_exact_cell(
        &point,
        &pointer(written),
        crate::kernel::LoadKind::Int32,
        4,
    );
    let canonical = crate::kernel::eval::load_variable_for_exact_cell(
        &point,
        &pointer(index),
        crate::kernel::LoadKind::Int32,
        4,
    );
    (load, canonical)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_shifts_preserve_the_count_root_and_signed_result() {
        use MachineBinaryOp::{ShiftLeft, ShiftRight};
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [T::Int64, T::UInt64] {
            let left = KernelTerm::machine_word(format, u128::from(i64::MIN as u64));
            for (count_format, bits) in [(T::UInt32, 2), (T::UInt16, 64), (T::UInt128, 1 << 90)] {
                let count = KernelTerm::machine_word(count_format, bits);
                for op in [ShiftLeft, ShiftRight] {
                    let expected = OldMachineTerm::machine_binary(
                        format,
                        op,
                        left.machine_literal().unwrap().old_term(),
                        count.machine_literal().unwrap().old_term(),
                    );
                    let before = KernelTermExport::machine_export_count();
                    let results = [
                        comparison_binary(format, op, left.clone(), count.clone()),
                        selected_literal_binary(format, op, &left, &count).unwrap(),
                    ];
                    assert_eq!(KernelTermExport::machine_export_count(), before);
                    for rewritten in results {
                        if let KernelTermNode::MachineBinary { arguments, .. } = rewritten.node() {
                            assert_eq!(arguments[1], count);
                        }
                        assert_eq!(KernelTermExport::machine(&rewritten).unwrap(), expected);
                    }
                }
            }
        }
    }

    #[test]
    fn selected_narrow_literals_fold_at_the_operator_width_and_keep_invalid_counts() {
        use MachineBinaryOp::{BitwiseAnd, Multiply, ShiftLeft};
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
            let left = KernelTerm::machine_word(format, format.format().mask());
            for (op, right_format, bits) in [
                (Multiply, format, 2),
                (BitwiseAnd, format, 7),
                (ShiftLeft, T::Int32, 3),
                (ShiftLeft, T::UInt32, u128::from(format.format().bits())),
                (ShiftLeft, T::UInt64, 1),
            ] {
                let right = KernelTerm::machine_word(right_format, bits);
                let expected = OldMachineTerm::machine_binary(
                    format,
                    op,
                    left.machine_literal().unwrap().old_term(),
                    right.machine_literal().unwrap().old_term(),
                );
                let before = KernelTermExport::machine_export_count();
                let folded = selected_literal_binary(format, op, &left, &right).unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), before);
                if let KernelTermNode::MachineBinary { arguments, .. } = folded.node() {
                    assert_eq!(arguments[1], right);
                }
                assert_eq!(KernelTermExport::machine(&folded).unwrap(), expected);
            }
        }
    }

    #[test]
    fn selected_word32_literal_operators_keep_native_identities_refusals_and_count_widths() {
        use MachineBinaryOp as Op;
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for format in [T::Int32, T::UInt32] {
            for (left_type, bits) in [
                (T::UInt32, 0x8000_0000),
                (T::Int32, 7),
                (T::UInt32, 0),
                (T::Int32, 1),
                (T::Int32, u32::MAX.into()),
                (T::UInt64, 9),
                (T::UInt8, 1),
            ] {
                let left = KernelTerm::machine_word(left_type, bits);
                for (right_type, count) in [
                    (T::UInt32, 0),
                    (T::UInt32, 1),
                    (T::Int32, 31),
                    (T::UInt32, 32),
                    (T::Int32, u32::MAX.into()),
                    (T::UInt8, 1),
                    (T::UInt64, 1),
                    (T::UInt128, 1 << 79),
                ] {
                    let right = KernelTerm::machine_word(right_type, count);
                    for op in [
                        Op::Add,
                        Op::Subtract,
                        Op::Multiply,
                        Op::Divide,
                        Op::Remainder,
                        Op::ShiftLeft,
                        Op::ShiftRight,
                        Op::BitwiseAnd,
                        Op::BitwiseOr,
                        Op::BitwiseXor,
                    ] {
                        let expected = OldMachineTerm::machine_binary(
                            format,
                            op,
                            left.machine_literal().unwrap().old_term(),
                            right.machine_literal().unwrap().old_term(),
                        );
                        let before = KernelTermExport::machine_export_count();
                        let result = selected_literal_binary(format, op, &left, &right).unwrap();
                        assert_eq!(KernelTermExport::machine_export_count(), before);
                        if op.is_shift()
                            && right_type.format().bits() != 32
                            && let KernelTermNode::MachineBinary { arguments, .. } = result.node()
                        {
                            assert_eq!(arguments[1], right);
                        }
                        assert_eq!(
                            KernelTermExport::machine(&result).unwrap(),
                            expected,
                            "{format:?} {left_type:?} {op:?} {right_type:?} {count}"
                        );
                    }
                }
            }
        }
    }

    fn check_conditional_parity(
        format: MachineIntegerType,
        native: OldMachineTerm,
        guards: Vec<StoredConditionTerm>,
    ) {
        let root = imported(format, native.clone());
        for omitted in 0..=guards.len() {
            for refuted in [false, true] {
                let mut selected = PureFactContext::new();
                let mut conditions = HashMap::new();
                let mut logical = HashMap::new();
                for (index, guard) in guards.iter().enumerate() {
                    if index == omitted && !refuted {
                        continue;
                    }
                    let truth = index != omitted;
                    if let Some(native) = guard.is_pointer_equality().then_some(guard) {
                        conditions.insert(native.clone(), truth);
                    } else {
                        logical.insert(guard.clone(), truth);
                    }
                    selected = selected.assume_condition_field(guard.clone(), truth);
                }
                let expected = TermRewrite::for_decided_guards(&conditions, &logical).bits(&native);
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite = TermRewrite::for_cited_conditions_with_context(
                    &conditions,
                    &logical,
                    &selected,
                    &selected,
                );
                let actual = rewrite.shared_machine_operand(&root).unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    actual,
                    imported(format, expected.clone()),
                    "{native:?}, omitted={omitted}, refuted={refuted}; actual={:?}; expected={:?}",
                    actual.node(),
                    imported(format, expected.clone()).node()
                );
            }
        }
    }

    #[test]
    fn a_variable_leaf_reserves_its_variable_before_rewriting() {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = Variable(999_941);
        let root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), leaf);
        let from = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999_940));
        let to = KernelTerm::written_machine_literal(MachineIntegerType::Int32, 1);
        let mut rewrite = TermRewrite::for_bits(&from, &to);
        assert!(!rewrite.source_variables_reserved);
        assert_eq!(rewrite.shared_machine_operand(&root), Some(root.clone()));
        assert!(rewrite.source_variables_reserved);
        assert!(rewrite.reserved_variables.contains(&leaf));
    }

    #[test]
    fn retained_float_to_integer_rewrite_folds_literals_and_keeps_nan_conversions() {
        let _session = crate::kernel::VerificationSession::enter();
        let id = Variable(999976);
        for (format, bits) in [
            (
                KernelFloatType::Float32,
                [0x3fc00000, 0x80000000, 0x7fc00001],
            ),
            (
                KernelFloatType::Float64,
                [0x3ff8000000000000, 0x8000000000000000, 0x7ff8000000000001],
            ),
        ] {
            let source = format.program_type();
            let variable = KernelTerm::variable(KernelType::Program(source), id);
            let carrier = match format {
                KernelFloatType::Float32 => MachineIntegerType::Int32,
                KernelFloatType::Float64 => MachineIntegerType::UInt64,
            };
            let from = KernelTerm::variable(KernelType::Program(carrier.program_type()), id);
            for target in [
                MachineIntegerType::Int8,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
            ] {
                let convert = |operand| {
                    KernelTerm::numeric_float_convert(target.program_type(), source, operand)
                        .unwrap()
                };
                let root = convert(variable.clone());
                for (bits, expected) in bits.into_iter().zip([Some(1), Some(0), None]) {
                    let to = KernelTerm::written_machine_literal(carrier, u128::from(bits));
                    let expected = match expected {
                        Some(value) => KernelTerm::written_machine_literal(target, value),
                        None => convert(format.literal_from_bits(bits)),
                    };
                    let exports = KernelTermExport::float_export_count();
                    let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
                    assert_eq!(rewrite.shared_machine_operand(&root), Some(expected));
                    assert_eq!(rewrite.refusal(), None);
                    assert_eq!(KernelTermExport::float_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn shared_conditional_remainders_preserve_selected_guards() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let n = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                OldMachineTerm::var(Variable(985001)),
                OldMachineTerm::var(Variable(985002)),
            );
            let constant = |number| {
                crate::kernel::machine_integer::range::constant_word(
                    format,
                    &num_bigint::BigInt::from(number),
                )
                .unwrap()
            };
            for divisor in [0, 1, 5] {
                let d = constant(divisor);
                let inputs = [
                    n.clone(),
                    OldMachineTerm::written_binary(
                        format,
                        MachineBinaryOp::Subtract,
                        n.clone(),
                        d.clone(),
                    ),
                    OldMachineTerm::written_binary(
                        format,
                        MachineBinaryOp::Subtract,
                        n.clone(),
                        OldMachineTerm::written_binary(
                            format,
                            MachineBinaryOp::Remainder,
                            n.clone(),
                            d.clone(),
                        ),
                    ),
                ];
                for input in inputs {
                    let native = OldMachineTerm::written_binary(
                        format,
                        MachineBinaryOp::Remainder,
                        input,
                        d.clone(),
                    );
                    let guards = native
                        .guarded_remainder_rewrite()
                        .map(|(guards, _)| guards)
                        .unwrap_or_default();
                    check_conditional_parity(format, native, guards);
                }
            }
        }
    }

    #[test]
    fn shared_conditional_low_word_multiple_requires_the_full_width_bound() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType as T;
        let n = OldMachineTerm::uint64_add(
            OldMachineTerm::var(Variable(985021)),
            OldMachineTerm::var(Variable(985022)),
        );
        let d = OldMachineTerm::uint64_constant(5);
        let multiple =
            OldMachineTerm::uint64_subtract(n.clone(), OldMachineTerm::uint64_remainder(n, d));
        let low = OldMachineTerm::uint32_from_64(multiple);
        for low in [
            low.clone(),
            OldMachineTerm::sign_cast32(T::UInt32, T::Int32, low),
        ] {
            let input = OldMachineTerm::written_binary(
                T::Int32,
                MachineBinaryOp::Remainder,
                low,
                OldMachineTerm::constant(5),
            );
            let guards = input.guarded_remainder_rewrite().unwrap().0;
            check_conditional_parity(T::Int32, input, guards);
        }
    }

    #[test]
    fn shared_conditional_narrowing_preserves_source_width_and_every_bound() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType as T;
        for source in [
            T::Int8,
            T::UInt8,
            T::Int16,
            T::UInt16,
            T::Int32,
            T::UInt32,
            T::Int64,
            T::UInt64,
        ] {
            for destination in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
                let value = if source.format().bits() >= 32 {
                    OldMachineTerm::written_binary(
                        source,
                        MachineBinaryOp::Add,
                        OldMachineTerm::var(Variable(985011)),
                        OldMachineTerm::var(Variable(985012)),
                    )
                } else {
                    OldMachineTerm::var(Variable(985011))
                };
                let Some((bounds, _)) = crate::kernel::assumptions::narrowed_cast_identity(
                    MachineOperandView::Old(&value),
                    source,
                    destination,
                ) else {
                    continue;
                };
                let native = OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: destination,
                    to: T::Int32,
                    value: OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: source,
                        to: destination,
                        value: value.into(),
                    }
                    .into(),
                };
                let guards = bounds
                    .into_iter()
                    .map(|bound| bound.conditions[0].clone())
                    .collect();
                check_conditional_parity(T::Int32, native, guards);
            }
        }
    }

    #[test]
    fn wrapped_arithmetic_rewrites_the_observed_producer_without_materializing_a_word() {
        use crate::kernel::test_terms::{int32_add, int32_variable};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let from = int32_variable(992401);
        let to = int32_variable(992402);
        let sibling = int32_variable(992403);
        let producer = int32_add(from.clone(), sibling.clone());
        let observation = SharedMachineIntegerTerm::from_shared(format, producer).unwrap();
        let root = KernelTerm::machine_observation_leaf(format, observation);
        let exports = KernelTermExport::machine_export_count();
        let conversions = crate::omt_census::bits_conversion_count();
        let mut absent = TermRewrite::for_bits_checked(&to, &from);
        assert_eq!(
            absent.shared_machine_operand(&root).unwrap().id(),
            root.id()
        );
        assert!(!absent.replaced_anything());
        assert_eq!(absent.refusal(), None);
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert_eq!(result, int32_add(to.clone(), sibling));
        assert_eq!(crate::omt_census::bits_conversion_count(), conversions);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn unguarded_machine_observation_copy_keeps_shared_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable};
        let sum = int32_add(int32_variable(992400), int32_literal(1));
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            format,
            format,
            sum.clone(),
        );
        let input =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, cast).unwrap());
        let expected = IntegerTerm::from_machine(format, MachineOperandView::Shared(&sum)).unwrap();
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(TermRewrite::empty().integer(&input), expected);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn rewrite_conditional_casts_without_caching_the_native_conversion() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt16;
        let source: SharedIntegerTerm = IntegerTerm::var(Variable(1_006_641)).into();
        let target: SharedIntegerTerm = IntegerTerm::constant_i64(7).into();
        let guard = StoredConditionTerm::variable(Variable(1_006_642));
        let convert = KernelTerm::integer_to_machine(format, source.root().clone()).unwrap();
        let boolean = KernelTerm::bool_cast(format, KernelTerm::boolean_literal(true)).unwrap();
        let original = KernelTerm::machine_if_shared(
            format,
            [guard.kernel_operand(), convert.clone(), boolean.clone()],
        );
        let converted_target =
            KernelTerm::integer_to_machine(format, target.root().clone()).unwrap();
        for (mut rewrite, yes, no) in [
            (
                TermRewrite::for_integer_exact(&source, &target),
                converted_target,
                boolean.clone(),
            ),
            (
                TermRewrite::for_arithmetic_comparison(),
                convert.clone(),
                KernelTerm::machine_word(format, 1),
            ),
        ] {
            let expected = KernelTerm::machine_if_shared(format, [guard.kernel_operand(), yes, no]);
            let machine_exports = KernelTermExport::machine_export_count();
            let integer_exports = KernelTermExport::integer_export_count();
            let actual = rewrite.shared_machine_operand(&original).unwrap();
            assert!(!convert.has_cached_machine_leaf());
            assert!(!boolean.has_cached_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
            assert_eq!(KernelTermExport::integer_export_count(), integer_exports);
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn exact_integer_rewrites_preserve_shared_operator_and_cast_syntax() {
        let _session = crate::kernel::VerificationSession::enter();
        let source: SharedIntegerTerm = IntegerTerm::Variable(Variable(992401)).into();
        let target: SharedIntegerTerm = IntegerTerm::constant_i64(7).into();
        let formats = [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ];
        for format in formats {
            let conversion = OldMachineTerm::IntegerToMachine {
                value: source.clone(),
                destination: format,
            };
            let expression = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                conversion.clone(),
                conversion,
            );
            for destination in formats {
                for native in [
                    OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: format,
                        to: destination,
                        value: Box::new(expression.clone()),
                    },
                    OldMachineTerm::machine_integer_cast(format, destination, expression.clone()),
                ] {
                    let expected = TermRewrite::for_integer_exact(&source, &target).bits(&native);
                    let input = IntegerTerm::Machine(
                        SharedMachineIntegerTerm::from_shared(
                            destination,
                            imported(destination, native),
                        )
                        .unwrap(),
                    );
                    let expected = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                        destination,
                        expected,
                    ));
                    let exports = KernelTermExport::machine_export_count();
                    let mut rewrite = TermRewrite::for_integer_exact(&source, &target);
                    assert_eq!(
                        rewrite.integer(&input),
                        expected,
                        "{format:?} to {destination:?}"
                    );
                    assert!(rewrite.changed);
                    assert!(rewrite.refusal().is_none());
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn compound_machine_replacement_is_exact_and_does_not_rewrite_its_replacement() {
        use crate::kernel::test_terms::{int32_add, int32_multiply, int32_variable};
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b] = [992402, 992403].map(int32_variable);
        let source = int32_add(a.clone(), b.clone());
        let replacement = int32_add(source.clone(), a.clone());
        let reversed = int32_add(b, a);
        let square = |value: &KernelTerm| int32_multiply(value.clone(), value.clone());
        let exports = KernelTermExport::machine_export_count();
        for (root, expected) in [
            (source.clone(), replacement.clone()),
            (square(&source), square(&replacement)),
            (reversed.clone(), reversed),
        ] {
            let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
            assert_eq!(rewrite.shared_machine_operand(&root), Some(expected));
            assert_eq!(rewrite.refusal(), None);
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn exact_machine_literal_sources_keep_the_native_carrier_match() {
        use crate::kernel::test_terms::machine_literal;
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for (format, carriers, bits) in [
            (Int32, [Int32, UInt32], 1),
            (UInt32, [Int32, UInt32], u128::from(u32::MAX)),
            (Int64, [Int64, UInt64], u128::from(u64::MAX)),
            (UInt64, [Int64, UInt64], 1),
        ] {
            let replacement = machine_literal(format, 7);
            for source in carriers {
                let from = machine_literal(source, bits);
                for candidate in carriers {
                    let root =
                        machine_literal(candidate, bits).with_machine_observation_type(format);
                    let mut rewrite = TermRewrite::for_bits_checked(&from, &replacement);
                    let expected = if source == candidate {
                        &replacement
                    } else {
                        &root
                    };
                    assert_eq!(
                        rewrite.shared_machine_operand(&root).as_ref(),
                        Some(expected),
                        "{format:?}: {source:?} in {candidate:?}"
                    );
                    assert_eq!(rewrite.replaced_anything(), source == candidate);
                    assert_eq!(rewrite.refusal(), None);
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_integer_and_typed_variable_substitutions_preserve_scope() {
        use crate::kernel::test_terms::{
            int32_literal, int32_multiply, int32_var, integer_to_machine,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(992404);
        let replacement = IntegerTerm::constant_i64(5);
        let product = |integer, word| {
            int32_multiply(integer_to_machine(MachineIntegerType::Int32, integer), word)
        };
        let root = product(IntegerTerm::Variable(variable), int32_var(variable));
        let empty = BTreeMap::new();
        let exports = KernelTermExport::machine_export_count();
        for (shadowed, expected) in [
            (true, root.clone()),
            (false, product(replacement.clone(), int32_var(variable))),
        ] {
            let mut rewrite =
                TermRewrite::for_integer_variables(variable, &replacement, shadowed, &empty);
            assert_eq!(rewrite.shared_machine_operand(&root), Some(expected));
            assert_eq!(rewrite.refusal(), None);
        }

        // The same name occurs once as a mathematical Integer and once as
        // a program word. Each occurrence receives its own replacement.
        let c = BTreeMap::from([(
            variable,
            TypedProgramValueReplacement::Root(int32_literal(9)),
        )]);
        let expected = product(replacement.clone(), int32_literal(9));
        let integer = BTreeMap::from([(variable, replacement)]);
        let algebraic = BTreeMap::new();
        let mut rewrite = TermRewrite::for_typed_variables(&c, &integer, &algebraic);
        assert_eq!(rewrite.shared_machine_operand(&root), Some(expected));
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn variable_substitution_preserves_shared_arithmetic_and_is_query_local() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(992301));
        let formats = [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ];
        for format in formats {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
                MachineBinaryOp::BitwiseAnd,
            ] {
                let native =
                    OldMachineTerm::written_binary(format, op, variable.clone(), variable.clone());
                let root = imported(format, native.clone());
                for number in [0, 1, 7] {
                    let replacement = crate::kernel::machine_integer::range::constant_word(
                        format,
                        &number.into(),
                    )
                    .unwrap();
                    let variable_root =
                        crate::kernel::proof::term_rewrite::written_source_root(&variable);
                    let replacement_replacement =
                        crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                    let expected =
                        TermRewrite::for_bits_checked(&variable_root, &replacement_replacement)
                            .bits(&native);
                    let exports = KernelTermExport::machine_export_count();
                    let variable_root =
                        crate::kernel::proof::term_rewrite::written_source_root(&variable);
                    let replacement_replacement =
                        crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                    let mut rewrite =
                        TermRewrite::for_bits_checked(&variable_root, &replacement_replacement);
                    // Registered-read mode must not share replacement-dependent results.
                    rewrite.enable_registered_load_resolution();
                    let result = rewrite.shared_machine_operand(&root).unwrap();
                    assert_eq!(result, imported(format, expected));
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn signed_observation_retains_a_substituted_unsigned_carrier() {
        use crate::kernel::test_terms::{int32_variable, uint64_literal};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let source = int32_variable(992303);
        let replacement = uint64_literal(u64::MAX);
        let input = IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(
                format,
                source.with_machine_observation_type(format),
            )
            .unwrap(),
        );
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
        let IntegerTerm::Machine(actual) = rewrite.integer(&input) else {
            panic!("signed observation must keep the unsigned carrier")
        };
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(actual.ty(), format);
        assert_eq!(
            actual.operand_view().written_literal_bits(),
            Some((MachineIntegerType::UInt64, u128::from(u64::MAX)))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn variable_substitution_preserves_shared_cast_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(992302));
        let formats = [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ];
        for source in formats {
            for destination in formats {
                let native = OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                    value: Box::new(variable.clone()),
                };
                let root = imported(destination, native.clone());
                for replacement in [
                    variable.clone(),
                    crate::kernel::machine_integer::range::constant_word(source, &1.into())
                        .unwrap(),
                ] {
                    let variable_root =
                        crate::kernel::proof::term_rewrite::written_source_root(&variable);
                    let replacement_replacement =
                        crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                    let expected =
                        TermRewrite::for_bits_checked(&variable_root, &replacement_replacement)
                            .bits(&native);
                    let exports = KernelTermExport::machine_export_count();
                    let variable_root =
                        crate::kernel::proof::term_rewrite::written_source_root(&variable);
                    let replacement_replacement =
                        crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                    let result =
                        TermRewrite::for_bits_checked(&variable_root, &replacement_replacement)
                            .shared_machine_operand(&root)
                            .unwrap();
                    assert_eq!(
                        result,
                        imported(destination, expected),
                        "{source:?} to {destination:?}"
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn comparison_keeps_arithmetic_shared_when_a_read_exposes_an_integer_conversion() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        use crate::kernel::test_terms::{int32_var, integer_to_machine};
        let opaque = integer_to_machine(ty, IntegerTerm::Variable(Variable(992202)));
        let (load, _) = comparison_read_fixture(opaque.clone());
        let exports = KernelTermExport::machine_export_count();
        let rewritten =
            TermRewrite::for_arithmetic_comparison().shared_machine_operand(&int32_var(load));
        assert_eq!(rewritten, Some(opaque));
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let mut root = crate::kernel::eval::registered_scalar_read_term(&load, ty).unwrap();
        for _ in 0..4 {
            root = KernelTerm::machine_binary_shared(
                ty,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        let proposition = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessThan.condition(
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap()),
                IntegerTerm::constant_i64(0),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let _ = TermRewrite::arithmetic_comparison(&proposition);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn comparison_rewrite_preserves_values_and_state_separation() {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        use crate::kernel::test_terms::{
            conditions, int32_literal, int32_var as var, integer_to_machine,
        };
        let format = MachineIntegerType::Int32;
        let (seven, canonical_seven) = comparison_read_fixture(int32_literal(7));
        let (eight, _) = comparison_read_fixture(int32_literal(8));
        let (unknown, _) = comparison_read_fixture(integer_to_machine(
            format,
            IntegerTerm::Variable(Variable(992202)),
        ));
        for (left, right, expected) in [
            (var(seven), var(canonical_seven), Some(true)),
            (var(seven), int32_literal(7), Some(true)),
            (var(eight), int32_literal(7), Some(false)),
            (var(seven), var(eight), Some(false)),
            (var(unknown), int32_literal(7), None),
        ] {
            assert_eq!(
                {
                    let written = Proposition::condition_is(
                        conditions::compare(format, CompareRelation::Equal, &left, &right),
                        true,
                    );
                    let normalized =
                        TermRewrite::arithmetic_comparison(&written).unwrap_or(written);
                    let Proposition::ConditionIs(condition, true) = normalized else {
                        unreachable!()
                    };
                    facts.decide_boolean_operand(condition.producer_view())
                },
                expected,
                "{left:?} == {right:?}"
            );
        }
    }

    #[test]
    fn comparison_preserves_stored_value_premise_matching() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{conditions, int32_literal, int32_var, int32_variable};
        let (read, _) = comparison_read_fixture(int32_literal(7));
        let bound = int32_variable(992203);
        let claim = |value| {
            Proposition::condition_is(
                conditions::compare(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    &value,
                    &bound,
                ),
                true,
            )
        };
        assert!(
            crate::kernel::proof::fact_reasoning::condition_polarity_equivalent(
                &claim(int32_var(read)),
                &claim(int32_literal(7))
            )
        );
    }

    #[test]
    fn shared_integer_conversions_preserve_carriers_and_equality_authority() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let a = Variable(992211);
        let b = Variable(992212);
        let c = Variable(992213);
        let expression = |integer| {
            imported(
                format,
                OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::Add,
                    OldMachineTerm::IntegerToMachine {
                        destination: format,
                        value: IntegerTerm::Add(
                            IntegerTerm::Variable(integer).into(),
                            IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                                format,
                                OldMachineTerm::var(a),
                            ))
                            .into(),
                        )
                        .into(),
                    },
                    OldMachineTerm::var(c),
                ),
            )
        };
        let (left, right) = (expression(a), expression(b));
        let exports = KernelTermExport::machine_export_count();
        let observed = |root| SharedMachineIntegerTerm::from_shared(format, root).unwrap();
        let mut carriers = CarrierVariables::default();
        collect_machine_carriers(&observed(left.clone()), &mut carriers);
        assert_eq!(carriers.program_values, BTreeSet::from([a, c]));
        assert_eq!(carriers.integer, BTreeSet::from([a]));
        assert!(carriers.algebraic.is_empty());
        let condition = crate::kernel::IntegerComparisonOperator::Equal.condition(
            IntegerTerm::Machine(observed(left.clone())),
            IntegerTerm::Machine(observed(right)),
        );
        let parent = PureFactContext::new();
        assert_eq!(
            parent.decide_boolean_operand(condition.producer_view()),
            None
        );
        let child = parent.clone().assume_condition_field(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(IntegerTerm::Variable(a), IntegerTerm::Variable(b)),
            true,
        );
        assert_eq!(
            child.decide_boolean_operand(condition.producer_view()),
            Some(true)
        );
        assert_eq!(
            parent.decide_boolean_operand(condition.producer_view()),
            None
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // Explicit output still reconstructs the exact source and imports to
        // the same identity after the original boxed source has been dropped.
        let native = KernelTermExport::machine(&left).unwrap();
        assert_eq!(imported(format, native), left);
    }

    #[test]
    fn shared_comparison_reconstruction_matches_native_casts() {
        let _session = crate::kernel::VerificationSession::enter();
        let formats = [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ];
        for source in formats {
            for destination in formats {
                for inner in [
                    OldMachineTerm::var(Variable(992100)),
                    crate::kernel::machine_integer::range::constant_word(source, &1.into())
                        .unwrap(),
                ] {
                    for native in [
                        OldMachineTerm::Cast {
                            spelling: MachineCastSpelling::Generic,
                            from: source,
                            to: destination,
                            value: Box::new(inner.clone()),
                        },
                        OldMachineTerm::machine_integer_cast(source, destination, inner.clone()),
                        OldMachineTerm::Cast {
                            spelling: MachineCastSpelling::Generic,
                            from: source,
                            to: destination,
                            value: Box::new(OldMachineTerm::Cast {
                                spelling: MachineCastSpelling::Generic,
                                from: destination,
                                to: source,
                                value: Box::new(OldMachineTerm::var(Variable(992101))),
                            }),
                        },
                    ] {
                        let expected = TermRewrite::for_arithmetic_comparison().bits(&native);
                        let root = imported(destination, native.clone());
                        let exports = KernelTermExport::machine_export_count();
                        let actual = TermRewrite::for_arithmetic_comparison()
                            .shared_machine_operand(&root)
                            .unwrap();
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                        assert_eq!(actual, imported(destination, expected), "{native:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn shared_comparison_reconstruction_matches_native_arithmetic() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let x = OldMachineTerm::var(Variable(992001));
            let y = OldMachineTerm::var(Variable(992002));
            let zero =
                crate::kernel::machine_integer::range::constant_word(format, &0.into()).unwrap();
            let one =
                crate::kernel::machine_integer::range::constant_word(format, &1.into()).unwrap();
            let make = |op, a: OldMachineTerm, b: OldMachineTerm| {
                OldMachineTerm::written_binary(format, op, a, b)
            };
            let add = make(MachineBinaryOp::Add, x.clone(), y.clone());
            let sub = make(MachineBinaryOp::Subtract, x.clone(), y.clone());
            let neg = make(MachineBinaryOp::Subtract, zero.clone(), x.clone());
            let cases = [x.clone(), y, zero, one, add, sub, neg];
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftLeft,
                MachineBinaryOp::ShiftRight,
                MachineBinaryOp::BitwiseAnd,
            ] {
                for left in &cases {
                    for right in &cases {
                        let native = make(op, left.clone(), right.clone());
                        let expected = TermRewrite::for_arithmetic_comparison().bits(&native);
                        let root = imported(format, native);
                        let exports = KernelTermExport::machine_export_count();
                        let result = TermRewrite::for_arithmetic_comparison()
                            .shared_machine_operand(&root)
                            .unwrap();
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                        assert_eq!(
                            result,
                            imported(format, expected),
                            "{format:?} {op:?}: {left:?} {right:?}"
                        );
                    }
                }
            }
        }
    }
    #[test]
    fn index_rewrite_refuses_an_opaque_integer_replacement() {
        use crate::kernel::{
            Address, LoadKind, ProgramPoint, ProgramValue, PureFunctionArgument,
            SharedPureApplication, SymbolicMemory,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let from: SharedIntegerTerm = IntegerTerm::Variable(Variable(87654401)).into();
        let to: SharedIntegerTerm =
            IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
                "opaque_argument".into(),
                vec![PureFunctionArgument::Value(ProgramValue::UInt64(
                    crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::read_named(
                        ProgramPoint::at(&(crate::kernel::intern_memory(SymbolicMemory::new()))),
                        Box::new(Address::symbolic(Variable(87654402))),
                        LoadKind::Bits64,
                    )),
                ))],
            ))
            .into();
        assert!(
            KernelTermImport::default()
                .integer(&to)
                .has_opaque_observation_boundary()
        );
        let conversion =
            KernelTerm::integer_to_machine(format, KernelTermImport::default().integer(&from))
                .unwrap();
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::BitwiseOr,
            [conversion, KernelTerm::machine_word(format, 1)],
        );
        let index = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();

        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        assert_eq!(rewrite.shared_machine_operand(&root), None);
        // Before the fix, the rebuilt root lost its shared carrier and this panicked.
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        assert_eq!(rewrite.index_bits(&index), index);
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));

        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        assert!(rewrite.integer_observation(&index).is_err());
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));

        // An unrecognized floating signature cannot absorb a failed
        // substitution into its integer conversion argument.
        let call = KernelTerm::opaque_float_call(
            KernelFloatType::Float32,
            "opaque_float".into(),
            vec![WrittenWordSlot::IntegerConversion(
                from.clone(),
                format,
                Default::default(),
            )],
        );
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        assert_eq!(rewrite.float_root(FloatOperandView::Shared(&call)), call);
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert!(!call.node().written_call_has_native_output());

        let endpoint = SharedIntegerRangeEndpoint::from_shared(
            KernelTerm::integer_to_machine(
                MachineIntegerType::Int32,
                KernelTermImport::default().integer(&from),
            )
            .unwrap(),
        )
        .unwrap();
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        assert_eq!(rewrite.range_endpoint(&endpoint), endpoint);
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod scaling_tests {
    use super::*;
    include!("../../../scaling_tests/kernel/proof/shared_comparison.rs");
}

#[cfg(test)]
mod call_tests {
    use super::*;

    fn call(format: MachineIntegerType, argument: KernelTerm) -> KernelTerm {
        let application = SharedPureApplication::intern_fixture(
            "rewrite_call".into(),
            vec![PureFunctionArgument::SharedMachine(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, argument).unwrap(),
            )],
        );
        KernelTermImport::default().machine_call(format, &application)
    }

    #[test]
    fn unsized_pure_call_replay_keeps_nested_producers_cold() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let from = OldMachineTerm::var(Variable(996830));
        let to = OldMachineTerm::var(Variable(996831));
        let sibling = OldMachineTerm::var(Variable(996832));
        let written = |first: OldMachineTerm| OldMachineTerm::PureFunctionApplication {
            name: "outer".into(),
            arguments: vec![OldMachineTerm::PureFunctionApplication {
                name: "inner".into(),
                arguments: vec![first, sibling.clone()],
            }],
        };
        let observation = SharedMachineIntegerTerm::intern(format, written(from.clone()));
        let root = KernelTerm::machine_observation_leaf(format, observation);
        let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
        let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from_root, &to_replacement);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        drop(rewrite);
        assert!(!root.node().written_call_has_native_output());
        assert!(!result.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        for call in [&root, &result] {
            let Some((_, MachineCallWords::Written([WrittenWordSlot::Call(nested)]))) =
                MachineOperandView::Shared(call).word_call()
            else {
                panic!("nested call");
            };
            assert!(!nested.has_native_output());
            for slot in nested.parts().1 {
                let WrittenWordSlot::Leaf(_, cache) = slot else {
                    panic!("untyped variable");
                };
                assert!(cache.get().is_none());
            }
        }

        let (name, slots) = MachineOperandView::Shared(&result).word_call().unwrap();
        assert_eq!(name, "outer");
        let (format, name, children) = slots.nested_call(0).unwrap();
        assert_eq!(format, None);
        assert_eq!(name, "inner");
        let (format, selected) = children.argument(0).unwrap();
        assert_eq!(format, None);
        assert_eq!(selected.variable(), to.written_variable());
        assert_eq!(
            children.get(1).unwrap().variable(),
            sibling.written_variable()
        );
        assert_eq!(KernelTermExport::machine(&result).unwrap(), written(to));
    }

    #[test]
    fn unsized_mixed_call_keeps_boxing_and_read_selection_without_opening_the_call() {
        use crate::kernel::test_terms::{int32_literal, int32_value, int32_variable};

        let _session = VerificationSession::enter();
        let from = int32_variable(996844);
        let to = int32_literal(23);
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_exact_read();
        let address = Address::symbolic(Variable(996845));
        let read = KernelMemoryRead::at(point.clone(), &address).written_read(LoadKind::Bits64);
        let sibling = RetainedUInt64::from_read(read).unwrap();
        let integer = SharedIntegerTerm::from_root(KernelTerm::integer_literal(37.into()));
        let inner = WrittenWordSlot::mixed_call(
            "mixed".into(),
            [
                PureFunctionArgument::Value(int32_value(&from)),
                PureFunctionArgument::Integer(integer.clone()),
                PureFunctionArgument::Value(ProgramValue::UInt64(sibling.clone())),
                PureFunctionArgument::SharedMachine(
                    SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, from.clone())
                        .unwrap(),
                ),
            ],
            crate::kernel::DeclaredResultType::int32(),
        );
        let root =
            KernelTerm::written_word_call(MachineIntegerType::Int64, "outer".into(), [inner]);
        let before = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_ne!(result, root);
        assert_eq!(
            rewrite.shared_machine_operand(&result).unwrap().id(),
            result.id()
        );
        for (outer, expected) in [(&root, &from), (&result, &to)] {
            let Some(("outer", [WrittenWordSlot::MixedCall(inner)])) =
                outer.node().written_word_slots()
            else {
                panic!("nested mixed call");
            };
            let (
                "mixed",
                [
                    ApplicationSlot::Scalar {
                        producer: boxed,
                        output: a,
                    },
                    ApplicationSlot::Input(PureFunctionArgument::Integer(n)),
                    ApplicationSlot::Scalar {
                        producer: selected,
                        output: b,
                    },
                    ApplicationSlot::Input(PureFunctionArgument::SharedMachine(shared)),
                ],
            ) = inner.parts()
            else {
                panic!("ordered mixed arguments");
            };
            assert_eq!(boxed.written_operand_root(), Some(expected));
            assert_eq!(n, &integer);
            let retained = selected.retained_uint64_payload().expect("boxed uint64");
            assert_eq!(retained.operand_root().id(), sibling.operand_root().id());
            assert_eq!(
                retained.written_read().unwrap().written_read_parts(),
                (&point, &address, LoadKind::Bits64)
            );
            assert_eq!(shared.written_root(), Some(expected));
            assert!(a.get().is_none() && b.get().is_none());
            assert!(!inner.has_native_output());
            assert!(!outer.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn unsized_call_keeps_conversion_destinations_and_selected_count_when_a_sibling_changes() {
        let _session = VerificationSession::enter();
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        use MachineIntegerType as T;
        let from = int32_variable(996840);
        let to = int32_literal(13);
        let application = SharedPureApplication::intern_fixture("other_count".into(), vec![]);
        let guard = StoredConditionTerm::variable(Variable(996841));
        let value = SharedIntegerTerm::from_root(KernelTerm::variable(
            KernelType::Integer,
            Variable(996842),
        ));
        let root = KernelTerm::written_word_call(
            T::Int32,
            "with_conversions".into(),
            [
                WrittenWordSlot::rewritten_argument(from.clone()).unwrap(),
                WrittenWordSlot::BoolCast(T::UInt8, guard.clone(), Default::default()),
                WrittenWordSlot::IntegerConversion(value.clone(), T::Int64, Default::default()),
                WrittenWordSlot::rewritten_argument(KernelTerm::application_count(&application))
                    .unwrap(),
            ],
        );
        let before = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let rewritten = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_ne!(rewritten, root);
        for call in [&root, &rewritten] {
            let Some((
                "with_conversions",
                [
                    _,
                    WrittenWordSlot::BoolCast(T::UInt8, condition, b),
                    WrittenWordSlot::IntegerConversion(integer, T::Int64, i),
                    WrittenWordSlot::Produced(producer),
                ],
            )) = call.node().written_word_slots()
            else {
                panic!("typed conversion arguments")
            };
            assert_eq!(condition, &guard);
            assert_eq!(integer, &value);
            assert_eq!(
                producer.operand_root(),
                &KernelTerm::application_count(&application)
            );
            assert!(b.get().is_none() && i.get().is_none() && !producer.has_written_output());
            assert!(!call.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn selected_read_slots_keep_their_point_and_stay_cold_on_a_noop() {
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let address = Address::symbolic(Variable(996838));
        let source = crate::kernel::test_terms::int32_variable(996839);
        let replacement = crate::kernel::test_terms::int32_literal(47);
        let exports = KernelTermExport::machine_export_count();
        for (format, kind) in [
            (MachineIntegerType::Int32, LoadKind::UInt32),
            (MachineIntegerType::UInt128, LoadKind::UInt128),
        ] {
            let read = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
            let root = KernelTerm::from_owned_machine_read(format, read);
            let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
            let result = rewrite.shared_machine_operand(&root).unwrap();
            assert_eq!(result, root);
            assert_eq!(rewrite.refusal(), None);
            let Some(WrittenWordSlot::Read(read, cached)) = result.node().written_word_slot()
            else {
                panic!("retained read slot")
            };
            assert_eq!(read.written_read_parts(), (&point, &address, kind));
            assert!(cached.get().is_none());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn exact_arithmetic_replacement_in_a_nested_word_call_keeps_the_sibling() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable, stored};
        let _session = VerificationSession::enter();
        let [a, b] = [996836, 996837].map(int32_variable);
        let source = int32_add(a.clone(), b.clone());
        let other = int32_add(b, a);
        let to = int32_add(source.clone(), int32_literal(3));
        let wrap = |value| {
            KernelTerm::written_word_call(
                MachineIntegerType::UInt64,
                "outer".into(),
                [WrittenWordSlot::untyped_call(
                    "inner".into(),
                    [
                        WrittenWordSlot::from(stored(value)),
                        WrittenWordSlot::from(stored(other.clone())),
                    ],
                )],
            )
        };
        let input = wrap(source.clone());
        let expected = wrap(to.clone());
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &to);
        let output = rewrite.shared_machine_operand(&input).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert_eq!(output, expected);
        for call in [&input, &output] {
            assert!(!call.node().written_call_has_native_output());
            let (_, [WrittenWordSlot::Call(inner)]) = call.node().written_word_slots().unwrap()
            else {
                panic!("expected an untyped call")
            };
            assert!(!inner.has_native_output());
            for slot in inner.parts().1 {
                let WrittenWordSlot::Produced(value) = slot else {
                    panic!("arithmetic argument")
                };
                assert!(!value.has_written_output());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn exact_word_call_source_selects_before_descent_and_preserves_the_literal_carrier() {
        use crate::kernel::test_terms::{int32_literal, uint32_literal};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let source = KernelTerm::machine_word_call(format, "inner".into(), vec![int32_literal(7)]);
        let replacement =
            KernelTerm::machine_word_call(format, "keep".into(), vec![source.clone()]);
        let slot = |root| WrittenWordSlot::rewritten_argument(root).unwrap();
        let inner = |value| WrittenWordSlot::untyped_call("inner".into(), [slot(value)]);
        let outer = |first| {
            KernelTerm::written_word_call(
                MachineIntegerType::UInt64,
                "outer".into(),
                [first, inner(uint32_literal(7))],
            )
        };
        let input = outer(inner(int32_literal(7)));
        let expected = outer(slot(replacement.clone()));
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
        let output = rewrite.shared_machine_operand(&input).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert_eq!(output, expected);
        let (
            _,
            [
                WrittenWordSlot::Produced(producer),
                WrittenWordSlot::Call(other),
            ],
        ) = output.node().written_word_slots().unwrap()
        else {
            panic!("selected argument")
        };
        assert_eq!(producer.operand_root(), &replacement);
        assert!(!producer.has_written_output());
        assert!(!other.has_native_output());
        assert!(!input.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn exact_mixed_call_source_matches_boxed_arguments_but_not_a_word_only_call() {
        use crate::kernel::test_terms::{int32_literal, int32_value, int32_variable};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let argument = int32_variable(996842);
        let source = call(format, argument.clone());
        let mixed = WrittenWordSlot::mixed_call(
            "rewrite_call".into(),
            [PureFunctionArgument::Value(int32_value(&argument))],
            crate::kernel::DeclaredResultType::int32(),
        );
        let replacement = int32_literal(42);
        let outer = |first| {
            KernelTerm::written_word_call(
                format,
                "outer".into(),
                [
                    first,
                    WrittenWordSlot::untyped_call(
                        "rewrite_call".into(),
                        [WrittenWordSlot::rewritten_argument(argument.clone()).unwrap()],
                    ),
                ],
            )
        };
        let input = outer(mixed);
        let expected = outer(WrittenWordSlot::rewritten_argument(replacement.clone()).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
        assert_eq!(rewrite.shared_machine_operand(&input), Some(expected));
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert!(!input.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn opaque_float_inputs_rewrite_the_selected_integer_producer_without_export() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable};
        let _session = VerificationSession::enter();
        let from = int32_variable(996855);
        let to = int32_variable(996856);
        let operand = |value| int32_add(value, int32_literal(7));
        let original = operand(from.clone());
        let input =
            KernelTerm::opaque_float_replacement(KernelFloatType::Float64, &original).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        let mut unchanged = TermRewrite::for_bits_checked(&to, &from);
        assert_eq!(
            unchanged.float_root(FloatOperandView::Shared(&input)),
            input
        );
        assert_eq!(unchanged.refusal(), None);
        assert!(!unchanged.replaced_anything());
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.float_root(FloatOperandView::Shared(&input));
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert_eq!(result.ty(), input.ty());
        for (root, expected) in [(&input, original), (&result, operand(to.clone()))] {
            let Some(WrittenWordSlot::Produced(producer)) = root.node().written_word_slot() else {
                panic!("retained integer operand")
            };
            assert_eq!(producer.operand_root(), &expected);
            assert!(!producer.has_written_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

    #[test]
    fn opaque_float_call_source_uses_the_selected_machine_replacement_once() {
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let arg = int32_variable(996843);
        let source =
            KernelTerm::machine_word_call(format, "opaque_float".into(), vec![arg.clone()]);
        let replacement = int32_literal(0x7fc0_0012);
        let float = KernelFloatType::Float32;
        let input = KernelTerm::opaque_float_call(
            float,
            "opaque_float".into(),
            vec![WrittenWordSlot::rewritten_argument(arg).unwrap()],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
        let result = rewrite.float_root(FloatOperandView::Shared(&input));
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert_eq!(result, float.written_literal(format, 0x7fc0_0012));
        assert!(!input.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn unsized_non_integer_reads_select_the_new_address_at_the_original_point() {
        let _session = VerificationSession::enter();
        let [from, to] = [Variable(996852), Variable(996853)].map(Address::symbolic);
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let parameter = crate::kernel::TypeParameterName::intern("WordCallRead");
        let call = |address: &Address| {
            KernelTerm::written_word_call(
                MachineIntegerType::Int32,
                "read_words".into(),
                [
                    LoadKind::Float32,
                    LoadKind::Float64,
                    LoadKind::Algebraic(parameter),
                ]
                .map(|kind| {
                    WrittenWordSlot::Read(
                        KernelMemoryRead::at(point.clone(), address).written_read(kind),
                        Default::default(),
                    )
                }),
            )
        };
        let input = call(&from);
        let expected = call(&to);
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        let mut rewrite = TermRewrite::for_pointer_exact(&from, &to);
        let output = rewrite.shared_machine_operand(&input).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        assert_eq!(output, expected);
        for (root, address) in [(&input, &from), (&output, &to)] {
            let (_, slots) = root.node().written_word_slots().unwrap();
            for slot in slots {
                let WrittenWordSlot::Read(read, cached) = slot else {
                    panic!("read")
                };
                let (at, selected, _) = read.written_read_parts();
                assert_eq!(at, &point);
                assert_eq!(selected, address);
                assert!(cached.get().is_none());
            }
            assert!(!root.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

    #[test]
    fn unsized_float_arguments_retain_the_selected_root_when_the_operation_changes_kind() {
        let _session = VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let variable =
            |n| KernelTerm::variable(KernelType::Program(format.program_type()), Variable(n));
        let arg = variable(996850);
        let other = variable(996851);
        let operation = KernelTerm::float_negate(format, arg.clone()).unwrap();
        let literal = format.written_literal(MachineIntegerType::UInt32, 0x8000_0000);
        let call = |value| {
            KernelTerm::written_word_call(
                MachineIntegerType::Int64,
                "float_word".into(),
                [WrittenWordSlot::Float(value)],
            )
        };
        let input = call(operation.clone());
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        for (from, to, expected) in [
            (
                &arg,
                &other,
                KernelTerm::float_negate(format, other.clone()).unwrap(),
            ),
            (&operation, &literal, literal.clone()),
            (&other, &literal, operation.clone()),
        ] {
            let mut rewrite = TermRewrite::for_float_exact(
                FloatOperandView::Shared(from),
                FloatOperandView::Shared(to),
            );
            let output = rewrite.shared_machine_operand(&input).unwrap();
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(output, call(expected.clone()));
            assert_eq!(rewrite.replaced_anything(), expected != operation);
            let (_, [WrittenWordSlot::Float(value)]) = output.node().written_word_slots().unwrap()
            else {
                panic!("typed floating argument")
            };
            assert_eq!(value, &expected);
            assert!(!value.has_cached_machine_leaf());
            assert!(!output.node().written_call_has_native_output());
        }
        assert!(!operation.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

    #[test]
    fn written_numeric_calls_use_the_signature_before_the_observation_width() {
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        let _session = VerificationSession::enter();
        let observed = MachineIntegerType::UInt64;
        let source = int32_variable(996847);
        let slot = |root| WrittenWordSlot::rewritten_argument(root).unwrap();
        let call =
            |input| KernelTerm::written_word_call(observed, "c_float32_to_int32".into(), [input]);
        let input = call(slot(source.clone()));
        let other = int32_variable(996848);
        let float = KernelFloatType::Float32;
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(996848));
        let convert = |root| {
            KernelTerm::numeric_float_convert(ProgramType::Int32, ProgramType::Float32, root)
                .unwrap()
                .with_machine_observation_type(observed)
        };
        let nan = 0x7fc0_0037;
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        for (to, expected) in [
            (other.clone(), convert(variable)),
            (
                int32_literal(0xbfc0_0000),
                int32_literal(u32::MAX).with_machine_observation_type(observed),
            ),
            (
                int32_literal(nan),
                convert(float.written_literal(MachineIntegerType::Int32, nan.into())),
            ),
        ] {
            let mut rewrite = TermRewrite::for_bits_checked(&source, &to);
            let result = rewrite.shared_machine_operand(&input).unwrap();
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(result, expected);
            assert!(!input.node().written_call_has_native_output());
        }
        let nested = call(WrittenWordSlot::untyped_call(
            "c_int32_to_float32".into(),
            [slot(source.clone())],
        ));
        let expected = convert(
            KernelTerm::numeric_float_convert(
                ProgramType::Float32,
                ProgramType::Int32,
                other.clone(),
            )
            .unwrap(),
        );
        let mut rewrite = TermRewrite::for_bits_checked(&source, &other);
        assert_eq!(rewrite.shared_machine_operand(&nested), Some(expected));
        assert_eq!(rewrite.refusal(), None);
        assert!(!nested.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::float_export_count(), floats);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn nested_numeric_calls_fold_only_defined_literals_at_their_own_formats() {
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        let _session = VerificationSession::enter();
        let from = int32_variable(996835);
        let call = |name: &str, operand| WrittenWordSlot::untyped_call(name.into(), [operand]);
        let wrap = |slot| {
            KernelTerm::written_word_call(MachineIntegerType::UInt16, "outer".into(), [slot])
        };
        let leaf = |root: &KernelTerm| WrittenWordSlot::rewritten_argument(root.clone()).unwrap();
        let nested = |root: &KernelTerm| {
            wrap(call(
                "c_float64_to_int32",
                call("c_float32_to_float64", leaf(root)),
            ))
        };
        let source = nested(&from);
        let exports = KernelTermExport::machine_export_count();
        for (bits, expected) in [
            (0xbfc0_0000, wrap(leaf(&int32_literal(u32::MAX)))),
            (
                0x7fc0_0000,
                wrap(call(
                    "c_float64_to_int32",
                    leaf(&KernelTerm::machine_word(
                        MachineIntegerType::UInt64,
                        0x7ff8_0000_0000_0000,
                    )),
                )),
            ),
        ] {
            let to = int32_literal(bits);
            let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
            let output = rewrite.shared_machine_operand(&source).unwrap();
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(output, expected);
            assert!(!output.node().written_call_has_native_output());
        }
        let (_, [WrittenWordSlot::Call(outer)]) = source.node().written_word_slots().unwrap()
        else {
            panic!("float64 conversion")
        };
        let (_, [WrittenWordSlot::Call(inner)]) = outer.parts() else {
            panic!("float32 conversion")
        };
        assert!(!outer.has_native_output());
        assert!(!inner.has_native_output());
        assert!(!source.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn unsized_call_replay_keeps_literal_width_and_a_sibling_read_cold() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let from = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(996833));
        let to = KernelTerm::written_machine_literal(MachineIntegerType::UInt8, 0x101);
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let address = Address::symbolic(Variable(996834));
        let kind = LoadKind::UInt16;
        let read = KernelMemoryRead::at(point.clone(), &address).written_read(kind);
        let root = KernelTerm::written_word_call(
            format,
            "unsized_read".into(),
            [
                WrittenWordSlot::rewritten_argument(from.clone()).unwrap(),
                WrittenWordSlot::Read(read, Default::default()),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        for call in [&root, &result] {
            let Some((
                "unsized_read",
                [
                    WrittenWordSlot::Leaf(_, leaf),
                    WrittenWordSlot::Read(read, output),
                ],
            )) = call.node().written_word_slots()
            else {
                panic!("two unsized arguments");
            };
            assert_eq!(read.written_read_parts(), (&point, &address, kind));
            assert!(leaf.get().is_none());
            assert!(output.get().is_none());
            assert!(!call.node().written_call_has_native_output());
        }
        let (_, slots) = result.node().written_word_slots().unwrap();
        let (written, argument) = slots[0].argument();
        assert_eq!(written, Some(MachineIntegerType::UInt8));
        assert_eq!(
            argument.written_literal_bits(),
            Some((MachineIntegerType::UInt8, 0x101))
        );
        // Select the literal at its own written width, even though the
        // containing call returns an unrelated machine format.
        let mut restore = TermRewrite::for_bits_checked(&to, &from);
        assert_eq!(restore.shared_machine_operand(&result), Some(root.clone()));
        assert_eq!(restore.refusal(), None);
        assert!(restore.replaced_anything());
        assert!(!result.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn machine_call_rewrite_keeps_the_pure_conversion_and_mixed_call_producers() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(ProgramType::Int32);
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        let from = int32_variable(995853);
        let variable =
            |n| KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(n));
        let conversion = |operand| {
            KernelTerm::numeric_float_convert(ProgramType::Int32, ProgramType::Float32, operand)
                .unwrap()
        };
        let sibling = KernelTerm::integer_literal(3.into());
        let call = KernelTerm::fixture_call(
            ty,
            "mixed_conversion".into(),
            vec![sibling.clone(), conversion(variable(995853))],
        );
        let exports = KernelTermExport::machine_export_count();
        for (to, expected) in [
            (int32_variable(995854), conversion(variable(995854))),
            (int32_literal(0x3fc0_0000), int32_literal(1)),
            (
                int32_literal(0x7fc0_1234),
                conversion(KernelFloatType::Float32.written_literal(format, 0x7fc0_1234)),
            ),
        ] {
            let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
            let result = rewrite.shared_machine_operand(&call).unwrap();
            assert_eq!(rewrite.refusal(), None);
            assert!(!call.has_cached_machine_leaf());
            let KernelTermNode::Call { name, arguments } = result.node() else {
                panic!("mixed call")
            };
            assert_eq!(name, "mixed_conversion");
            assert_eq!(arguments[0], sibling);
            assert_eq!(arguments[1], expected);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn mixed_call_observation_rewrites_a_retained_argument_without_exporting_the_call() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let name = "observed_mixed_call";
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        let from = int32_variable(995_863);
        let integer = SharedIntegerTerm::from(IntegerTerm::constant_i64(11));
        let application = SharedPureApplication::intern_fixture(
            name.into(),
            vec![
                PureFunctionArgument::SharedMachine(
                    SharedMachineIntegerTerm::from_shared(format, from.clone()).unwrap(),
                ),
                PureFunctionArgument::Integer(integer.clone()),
            ],
        );
        let observation = SharedMachineIntegerTerm::from_shared(
            format,
            KernelTermImport::click_call_root(format, &application),
        )
        .unwrap();
        let root = KernelTerm::machine_observation_leaf(format, observation);
        let missing = int32_variable(995_864);
        let to = int32_literal(7);
        let mut noop = TermRewrite::for_bits_checked(&missing, &to);
        assert_eq!(noop.shared_machine_operand(&root), Some(root.clone()));
        assert_eq!(noop.refusal(), None);
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(!application.has_native_call_output());
        let result = result.captured_machine_application().unwrap();
        assert_eq!(result.name(), name);
        assert_eq!(result.arity(), 2);
        let PureFunctionArgument::SharedMachine(word) = result.argument(0) else {
            panic!("machine argument sort");
        };
        assert_eq!(word.ty(), format);
        assert_eq!(word.operand_view().word32_constant(), Some(7));
        assert_eq!(result.argument(1), &PureFunctionArgument::Integer(integer));
        assert!(!result.has_native_call_output());
    }

    #[test]
    fn descriptor_backed_mixed_call_replay_keeps_scalar_match_cold() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        use crate::kernel::test_terms::{int32_literal, int32_value, int32_variable};
        let variable = int32_variable(996_097);
        let word = KernelMatch::new(
            variable.ty().clone(),
            KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![])),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                variable.clone(),
            )],
        )
        .unwrap()
        .into_term();
        let application = SharedPureApplication::intern_fixture(
            "observed_value_descriptor".into(),
            vec![
                PureFunctionArgument::Value(int32_value(word.clone())),
                PureFunctionArgument::Integer(IntegerTerm::constant_i64(11).into()),
            ],
        );
        let observation = SharedMachineIntegerTerm::from_shared(
            format,
            KernelTermImport::click_call_root(format, &application),
        )
        .unwrap();
        let captured = observation.captured_machine_application().unwrap();
        assert_eq!(captured.payload_id(), application.payload_id());
        assert_eq!(
            captured.written_machine_argument(0).unwrap().root(),
            Some(&word)
        );
        let root = KernelTerm::machine_observation_leaf(format, observation);
        let before = (
            KernelTermExport::machine_export_count(),
            crate::kernel::KernelMatch::scalar_output_count(),
        );
        let missing = int32_variable(996_098);
        let to = int32_literal(9);
        let mut rewrite = TermRewrite::for_bits_checked(&missing, &to);
        assert_eq!(rewrite.shared_machine_operand(&root), Some(root.clone()));
        assert_eq!(rewrite.refusal(), None);
        assert!(!application.has_native_call_output());
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                crate::kernel::KernelMatch::scalar_output_count()
            ),
            before
        );

        let mut rewrite = TermRewrite::for_bits_checked(&variable, &to);
        let result = rewrite.rewrite_application(&application).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(result.name(), application.name());
        assert_eq!(result.arity(), 2);
        assert_eq!(result.argument(1), application.argument(1));
        let PureFunctionArgument::Value(ProgramValue::Int32(word)) = result.argument(0) else {
            panic!("the rewritten match keeps its written argument carrier");
        };
        let KernelTermNode::Match(matched) = word.operand_root().node() else {
            panic!("retained match");
        };
        assert_eq!(matched.arguments[1], to);
    }

    #[test]
    fn common_calls_rewrite_arguments_and_keep_exact_noop_roots() {
        use crate::kernel::test_terms::{int32_variable, machine_variable};
        let _session = VerificationSession::enter();
        let from = int32_variable(995860);
        let to = int32_variable(995861);
        let missing = int32_variable(995862);
        for format in crate::kernel::machine_integer::FORMATS {
            let root = call(format, from.clone());
            let expected = call(format, to.clone());
            let exports = KernelTermExport::machine_export_count();
            let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
            let result = rewrite.shared_machine_operand(&root).unwrap();
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(result, expected);
            assert_ne!(result, root);
            let mut noop = TermRewrite::for_bits_checked(&missing, &to);
            assert_eq!(noop.shared_machine_operand(&root), Some(root.clone()));
            assert_eq!(noop.refusal(), None);
            let mut exact = TermRewrite::for_bits_checked(&root, &to);
            assert_eq!(
                exact.shared_machine_operand(&root),
                Some(machine_variable(format, Variable(995861)))
            );
            assert_eq!(exact.refusal(), None);
            assert_eq!(KernelTermExport::machine_export_count(), exports);

            // The source matcher also admits the compatibility spelling
            // supplied by callers that have not migrated their inputs.
            let written = KernelTermExport::machine(&root).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let mut matcher = crate::kernel::proof::machine_source_match::MachineSourceMatcher::new(
                MachineOperandView::Old(&written),
            );
            assert_eq!(matcher.matches(format, &root), Some(true));
            assert_eq!(matcher.matches(format, &result), Some(false));
            let retained = KernelTerm::retained_native_machine_operand(format, &written);
            assert!(crate::kernel::shared_machine_syntax_equal(&root, &retained));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn common_call_substitution_preserves_capture_avoidance_inside_arguments() {
        use crate::kernel::test_terms::{
            int32_add, int32_fold_node, int32_literal, int32_value, int32_var,
        };
        let _session = VerificationSession::enter();
        let from = int32_var(Variable(995890));
        let accumulator = Variable(995891);
        let item = Variable(995892);
        let to = int32_var(accumulator);
        let fold = |initial: KernelTerm, bound| {
            int32_fold_node(
                int32_literal(0),
                int32_literal(3),
                initial.clone(),
                bound,
                item,
                int32_add(int32_var(bound), initial),
            )
        };
        let application = SharedPureApplication::intern_fixture(
            "binder_call".into(),
            vec![PureFunctionArgument::Value(int32_value(fold(
                from.clone(),
                accumulator,
            )))],
        );
        let root =
            KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application);
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let KernelTermNode::Call { name, arguments } = result.node() else {
            panic!("rewritten call");
        };
        assert_eq!(name, "binder_call");
        let KernelTermNode::Fold(rewritten) = arguments[0].node() else {
            panic!("retained fold argument");
        };
        assert_ne!(rewritten.accumulator, accumulator);
        assert_ne!(rewritten.accumulator, item);
        assert_ne!(rewritten.accumulator, Variable(995890));
        assert_eq!(
            arguments.as_slice(),
            [fold(to.clone(), rewritten.accumulator)]
        );
        assert!(rewrite.scope.program_values.is_empty());
    }

    mod scaling_tests {
        use super::*;
        include!("../../../scaling_tests/kernel/proof/shared_call_rewrites.rs");
    }
}
