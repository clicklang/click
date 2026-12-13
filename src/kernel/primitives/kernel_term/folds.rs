//! Typed fold payloads with common expression children.
//! Bounds and initial value are outside the two binders; only the body is in
//! their scope. Construction reads no facts and performs no fold reduction.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum KernelFoldIndex {
    Int32,
    UInt64,
    Integer,
}

impl KernelFoldIndex {
    pub(crate) fn ty(self) -> KernelType {
        match self {
            Self::Int32 => KernelType::Program(MachineIntegerType::Int32.program_type()),
            Self::UInt64 => KernelType::Program(MachineIntegerType::UInt64.program_type()),
            Self::Integer => KernelType::Integer,
        }
    }
}

/// A shallow payload: expression children are common handles, not native
/// expression trees. Exact binder identities remain distinct from alpha keys.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelFold {
    pub(crate) index: KernelFoldIndex,
    pub(crate) accumulator: Variable,
    pub(crate) item: Variable,
    /// Start, end, initial value, body, in that order.
    pub(crate) arguments: [KernelTerm; 4],
    /// The accumulator's and item's written names, kept from the fold's
    /// lowering for raising. They take no part in identity or interning.
    pub(crate) names: FoldBinderNames,
}

enum Int32FoldBody {
    Accumulator,
    Item,
    Literal,
}

impl KernelFold {
    pub(crate) fn new(
        index: KernelFoldIndex,
        accumulator: Variable,
        item: Variable,
        arguments: [KernelTerm; 4],
    ) -> Result<Self, &'static str> {
        crate::instrumentation::record_deterministic_work(1);
        if arguments[0].ty() != &index.ty() || arguments[1].ty() != &index.ty() {
            return Err("fold bounds have the wrong index type");
        }
        if arguments[2].ty() != arguments[3].ty() {
            return Err("fold initial value and body have different types");
        }
        if arguments[2].ty() != &KernelType::Integer
            && !(index == KernelFoldIndex::Int32
                && arguments[2].ty() == &KernelType::Program(ProgramType::Int32))
        {
            return Err("unsupported fold result type");
        }
        Ok(Self {
            index,
            accumulator,
            item,
            arguments,
            names: FoldBinderNames::default(),
        })
    }

    /// This fold with the accumulator and item spelled as written.
    pub(crate) fn with_names(mut self, names: FoldBinderNames) -> Self {
        self.names = names;
        self
    }

    fn projection_or_literal_body(&self) -> Option<Int32FoldBody> {
        let body = &self.arguments[3];
        match body.node() {
            KernelTermNode::Variable(variable) if *variable == self.accumulator => {
                Some(Int32FoldBody::Accumulator)
            }
            KernelTermNode::Variable(variable) if *variable == self.item => {
                Some(Int32FoldBody::Item)
            }
            _ if body.machine_literal().is_some() => Some(Int32FoldBody::Literal),
            _ => None,
        }
    }

    pub(crate) fn has_projection_or_literal_body(&self) -> bool {
        self.projection_or_literal_body().is_some()
    }

    /// Read the result of an empty fold or a literal-bounded fold with a
    /// projection or constant callback. Empty folds never read the body.
    pub(crate) fn trivial_int32_result(&self) -> Option<KernelTerm> {
        if self.index != KernelFoldIndex::Int32
            || self.result_type() != &KernelType::Program(ProgramType::Int32)
        {
            return None;
        }
        let [start, end, initial, body] = &self.arguments;
        let end = match self.literal_machine_bounds() {
            Some((start, end)) if end <= start => return Some(initial.clone()),
            Some((_, end)) => end,
            _ if start == end || crate::kernel::shared_machine_syntax_equal(start, end) => {
                return Some(initial.clone());
            }
            _ => return None,
        };
        Some(match self.projection_or_literal_body()? {
            Int32FoldBody::Accumulator => initial.clone(),
            Int32FoldBody::Item => KernelTerm::int32_literal((end - 1) as u32),
            Int32FoldBody::Literal => body.clone(),
        })
    }

    pub(crate) fn is_short_nonempty_int32_range(start: i32, end: i32) -> bool {
        matches!(i64::from(end) - i64::from(start), 1 | 2)
    }

    /// A goal-local reading with a fixed iteration cap for general callbacks.
    pub(crate) fn bounded_int32_result(&self) -> Option<KernelTerm> {
        if let Some(result) = self.trivial_int32_result() {
            return Some(result);
        }
        if self.index != KernelFoldIndex::Int32 || self.result_type() != &self.index.ty() {
            return None;
        }
        let (start, end) = self.literal_machine_bounds()?;
        if !Self::is_short_nonempty_int32_range(start, end) {
            return None;
        }
        self.evaluate_literal_machine_range(start, end)
    }

    /// Reduce bounded folds beneath a selected machine operand.
    pub(in crate::kernel) fn reduce_bounded_int32_in(
        value: &SharedMachineIntegerTerm,
        reads: &mut std::collections::HashMap<u64, KernelTerm>,
    ) -> Option<KernelTerm> {
        let root = value.shared_operand()?;
        if !root.has_machine_folds() {
            return None;
        }
        let reduced = crate::kernel::memory_history::map_shared_machine_substitution_with_cache(
            value,
            |leaf| Some(leaf.clone()),
            crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
            |node| node.has_machine_folds() && !matches!(node.node(), KernelTermNode::Fold(_)),
            |node| {
                Ok(match node.node() {
                    KernelTermNode::Fold(fold) => fold.bounded_int32_result(),
                    _ => None,
                })
            },
            reads,
        )?;
        let reduced = reduced.shared_operand()?;
        (reduced != root).then(|| reduced.clone())
    }

    fn literal_machine_bounds(&self) -> Option<(i32, i32)> {
        let bound = |root: &KernelTerm| Some(root.machine_literal()?.word32()? as i32);
        Some((bound(&self.arguments[0])?, bound(&self.arguments[1])?))
    }

    /// Existing machine fold evaluation, used only by checking. Construction
    /// and lowering keep a symbolic fold unchanged.
    pub(crate) fn simplify_machine(&self) -> Option<KernelTerm> {
        if let Some(result) = self.trivial_int32_result() {
            return Some(result);
        }
        let Some((start, end)) = self.literal_machine_bounds() else {
            return Some(self.clone().into_term());
        };
        self.evaluate_literal_machine_range(start, end)
    }

    fn evaluate_literal_machine_range(&self, start: i32, end: i32) -> Option<KernelTerm> {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        let [_, _, initial, body] = &self.arguments;
        let mut value = initial.clone();
        let ty = KernelFoldIndex::Int32.ty();
        let accumulator = KernelTerm::variable(ty.clone(), self.accumulator);
        let item = KernelTerm::variable(ty, self.item);
        let substitute = |body: &KernelTerm, binder: &KernelTerm, value: &KernelTerm| {
            let mut rewrite = TermRewrite::for_bits(binder, value);
            rewrite.enable_registered_load_resolution();
            let result = rewrite.shared_machine_operand(body);
            let refusal = rewrite.refusal();
            result.filter(|_| refusal.is_none())
        };
        for index in start..end {
            crate::instrumentation::record_deterministic_work(1);
            // The literal has no free variables. Substitute it before inserting
            // the accumulator, whose value can contain a free copy of `item`.
            let index = KernelTerm::int32_literal(index as u32);
            let step = substitute(body, &item, &index)?;
            let result = substitute(&step, &accumulator, &value)?;
            let retained =
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, result)?;
            value = crate::kernel::memory_history::map_shared_pointer_index(
                &retained,
                |leaf| Some(leaf.clone()),
                crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
            )?
            .shared_operand()?
            .clone();
        }
        Some(value)
    }

    pub(crate) fn into_term(self) -> KernelTerm {
        KernelTerm::intern(self.result_type().clone(), KernelTermNode::Fold(self))
    }

    pub(crate) fn result_type(&self) -> &KernelType {
        self.arguments[2].ty()
    }

    pub(in crate::kernel) fn import_endpoint(
        format: MachineIntegerType,
        endpoint: &SharedIntegerRangeEndpoint,
    ) -> KernelTerm {
        match endpoint.machine_operand().shared_operand() {
            Some(root) => root.with_machine_observation_type(format),
            // A range endpoint already owns a numeric observation identity.
            // Reimporting an opaque call must not mint a new producer identity.
            None => {
                KernelTerm::machine_observation_leaf(format, endpoint.machine_operand().clone())
            }
        }
    }

    pub(crate) fn integer_index(
        import: &mut KernelTermImport,
        index: &IntegerRangeFoldIndex,
    ) -> (KernelFoldIndex, KernelTerm, KernelTerm) {
        match index {
            IntegerRangeFoldIndex::Int32 { start, end } => (
                KernelFoldIndex::Int32,
                Self::import_endpoint(MachineIntegerType::Int32, start),
                Self::import_endpoint(MachineIntegerType::Int32, end),
            ),
            IntegerRangeFoldIndex::UInt64 { start, end } => (
                KernelFoldIndex::UInt64,
                Self::import_endpoint(MachineIntegerType::UInt64, start),
                Self::import_endpoint(MachineIntegerType::UInt64, end),
            ),
            IntegerRangeFoldIndex::Integer { start, end } => (
                KernelFoldIndex::Integer,
                import.integer(start),
                import.integer(end),
            ),
        }
    }

    pub(crate) fn import_integer(
        import: &mut KernelTermImport,
        source: &IntegerTerm,
    ) -> Option<Self> {
        let IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } = source
        else {
            return None;
        };
        let (index, start, end) = Self::integer_index(import, index);
        Some(
            Self::new(
                index,
                *accumulator,
                *item,
                [start, end, import.integer(initial), import.integer(body)],
            )
            .expect("native Integer fold types"),
        )
    }

    pub(crate) fn import_machine(source: &OldMachineTerm) -> Option<Self> {
        Self::import_machine_in(&mut KernelTermImport::default(), source)
    }

    pub(crate) fn import_machine_in(
        import: &mut KernelTermImport,
        source: &OldMachineTerm,
    ) -> Option<Self> {
        let OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } = source
        else {
            return None;
        };
        Some(Self::from_machine_parts(
            import,
            *accumulator,
            *item,
            [start, end, initial, body],
        ))
    }

    pub(in crate::kernel) fn from_owned_machine_parts(
        accumulator: Variable,
        item: Variable,
        arguments: [OldMachineTerm; 4],
    ) -> Self {
        let arguments = arguments
            .map(|word| KernelTerm::owned_written_machine_operand(MachineIntegerType::Int32, word));
        Self::new(KernelFoldIndex::Int32, accumulator, item, arguments)
            .expect("native machine fold types")
    }

    pub(crate) fn from_machine_parts(
        import: &mut KernelTermImport,
        accumulator: Variable,
        item: Variable,
        arguments: [&OldMachineTerm; 4],
    ) -> Self {
        let arguments = arguments.map(|term| {
            KernelTerm::retained_machine_operand_in(
                import,
                MachineIntegerType::Int32,
                MachineOperandView::Old(term),
            )
        });
        Self::new(KernelFoldIndex::Int32, accumulator, item, arguments)
            .expect("native machine fold types")
    }

    /// Written result for tests exercising native proof entry points.
    #[cfg(test)]
    pub(in crate::kernel) fn checked_machine_word(
        start: OldMachineTerm,
        end: OldMachineTerm,
        initial: OldMachineTerm,
        accumulator: Variable,
        item: Variable,
        body: OldMachineTerm,
    ) -> OldMachineTerm {
        let fold = Self::from_machine_parts(
            &mut KernelTermImport::for_exact_field_inputs(),
            accumulator,
            item,
            [&start, &end, &initial, &body],
        );
        let result = fold.simplify_machine().unwrap_or_else(|| fold.into_term());
        KernelTermExport::machine(&result).expect("written int32 fold result")
    }

    /// Explicit compatibility boundary for the remaining Integer consumers.
    /// Machine endpoints retain common operands instead of exporting prefixes.
    pub(crate) fn integer_compatibility(
        &self,
        export: &mut KernelTermExport,
    ) -> Result<IntegerTerm, &'static str> {
        if self.result_type() != &KernelType::Integer {
            return Err("expected Integer fold result");
        }
        let [start, end, initial, body] = &self.arguments;
        let index = match self.index {
            KernelFoldIndex::Int32 | KernelFoldIndex::UInt64 => {
                let start = SharedIntegerRangeEndpoint::from_shared(start.clone())
                    .ok_or("unsupported shared fold endpoint")?;
                let end = SharedIntegerRangeEndpoint::from_shared(end.clone())
                    .ok_or("unsupported shared fold endpoint")?;
                if self.index == KernelFoldIndex::Int32 {
                    IntegerRangeFoldIndex::Int32 { start, end }
                } else {
                    IntegerRangeFoldIndex::UInt64 { start, end }
                }
            }
            KernelFoldIndex::Integer => IntegerRangeFoldIndex::Integer {
                start: export.integer(start)?,
                end: export.integer(end)?,
            },
        };
        Ok(IntegerTerm::RangeFold {
            index,
            initial: export.integer(initial)?,
            accumulator: self.accumulator,
            item: self.item,
            body: export.integer(body)?,
        })
    }

    /// Build the boxed reference term used by the native fold tests.
    #[cfg(test)]
    pub(crate) fn export_integer(
        &self,
        export: &mut KernelTermExport,
    ) -> Result<IntegerTerm, &'static str> {
        if self.result_type() != &KernelType::Integer {
            return Err("expected Integer fold result");
        }
        let [start, end, initial, body] = &self.arguments;
        let index = match self.index {
            KernelFoldIndex::Int32 | KernelFoldIndex::UInt64 => {
                let start = SharedIntegerRangeEndpoint::intern(KernelTermExport::machine(start)?);
                let end = SharedIntegerRangeEndpoint::intern(KernelTermExport::machine(end)?);
                if self.index == KernelFoldIndex::Int32 {
                    IntegerRangeFoldIndex::Int32 { start, end }
                } else {
                    IntegerRangeFoldIndex::UInt64 { start, end }
                }
            }
            KernelFoldIndex::Integer => IntegerRangeFoldIndex::Integer {
                start: export.integer(start)?,
                end: export.integer(end)?,
            },
        };
        Ok(IntegerTerm::RangeFold {
            index,
            initial: export.integer(initial)?,
            accumulator: self.accumulator,
            item: self.item,
            body: export.integer(body)?,
        })
    }

    pub(crate) fn export_machine(&self) -> Result<OldMachineTerm, &'static str> {
        if self.result_type() != &KernelType::Program(ProgramType::Int32) {
            return Err("expected int32 fold result");
        }
        let [start, end, initial, body] = &self.arguments;
        Ok(OldMachineTerm::RangeFold {
            start: Box::new(KernelTermExport::machine(start)?),
            end: Box::new(KernelTermExport::machine(end)?),
            initial: Box::new(KernelTermExport::machine(initial)?),
            accumulator: self.accumulator,
            item: self.item,
            body: Box::new(KernelTermExport::machine(body)?),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fold_payload_roundtrips_preserve_ranges_binders_and_unreduced_bodies() {
        let start = SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(Variable(10)));
        let end = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0));
        let indices = [
            IntegerRangeFoldIndex::Int32 {
                start: start.clone(),
                end: end.clone(),
            },
            IntegerRangeFoldIndex::UInt64 { start, end },
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::Variable(Variable(10)).into(),
                end: IntegerTerm::constant_i64(-3).into(),
            },
        ];
        for index in indices {
            let native = IntegerTerm::RangeFold {
                index,
                initial: IntegerTerm::constant_i64(7).into(),
                accumulator: Variable(11),
                item: Variable(12),
                body: IntegerTerm::Add(
                    IntegerTerm::Variable(Variable(11)).into(),
                    IntegerTerm::constant_i64(0).into(),
                )
                .into(),
            };
            let common =
                KernelFold::import_integer(&mut KernelTermImport::default(), &native).unwrap();
            assert_eq!(
                common
                    .export_integer(&mut KernelTermExport::default())
                    .unwrap(),
                native
            );
            assert_eq!(common.result_type(), &KernelType::Integer);
            assert!(common.export_machine().is_err());
            let mut changed = common.clone();
            changed.item = Variable(13);
            assert_ne!(common, changed);
        }
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(9)),
            end: Box::new(OldMachineTerm::constant(2)),
            initial: Box::new(OldMachineTerm::constant(7)),
            accumulator: Variable(11),
            item: Variable(12),
            body: Box::new(OldMachineTerm::var(Variable(11))),
        };
        let common = KernelFold::import_machine(&native).unwrap();
        assert_eq!(common.export_machine().unwrap(), native);
        assert!(
            common
                .export_integer(&mut KernelTermExport::default())
                .is_err()
        );
    }

    #[test]
    fn folds_differing_only_in_binder_names_intern_to_one_term() {
        let fold = |names: [&str; 2]| {
            KernelFold::new(
                KernelFoldIndex::Integer,
                Variable(21),
                Variable(22),
                [
                    KernelTerm::variable(KernelType::Integer, Variable(20)),
                    KernelTerm::variable(KernelType::Integer, Variable(23)),
                    KernelTerm::variable(KernelType::Integer, Variable(24)),
                    KernelTerm::variable(KernelType::Integer, Variable(21)),
                ],
            )
            .unwrap()
            .with_names(names.map(BinderName::written))
        };
        let written = fold(["total", "i"]);
        let renamed = fold(["sum", "k"]);
        assert_eq!(written, renamed);
        assert_eq!(written.clone().into_term().id(), renamed.into_term().id());
        assert_eq!(written.names[0].as_str(), Some("total"));
    }

    #[test]
    fn fold_payload_rejects_mixed_bounds_results_and_unsupported_machine_sorts() {
        let int = KernelTerm::variable(KernelType::Integer, Variable(1));
        let machine = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(2));
        let wide = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(3));
        for (index, args) in [
            (
                KernelFoldIndex::Integer,
                [int.clone(), machine.clone(), int.clone(), int.clone()],
            ),
            (
                KernelFoldIndex::Int32,
                [
                    machine.clone(),
                    machine.clone(),
                    machine.clone(),
                    int.clone(),
                ],
            ),
            (
                KernelFoldIndex::UInt64,
                [wide.clone(), wide.clone(), wide.clone(), wide],
            ),
        ] {
            assert!(KernelFold::new(index, Variable(4), Variable(5), args).is_err());
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/folds.rs");
}

#[cfg(test)]
mod producer_tests {
    use super::*;

    #[test]
    fn fold_syntax_order_preserves_native_conditional_bodies() {
        let _session = crate::kernel::VerificationSession::enter();
        let make = |guard, branch| OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::var(Variable(991131))),
            initial: Box::new(OldMachineTerm::constant(0)),
            accumulator: Variable(991132),
            item: Variable(991133),
            body: Box::new(OldMachineTerm::If {
                condition: crate::kernel::StoredConditionTerm::variable(Variable(guard)),
                then_term: Box::new(OldMachineTerm::var(Variable(branch))),
                else_term: Box::new(OldMachineTerm::var(Variable(991132))),
            }),
        };
        let first = make(991134, 991135);
        for second in [first.clone(), make(991136, 991135), make(991134, 991137)] {
            let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &first);
            let other = KernelTermImport::default().machine(MachineIntegerType::Int32, &second);
            let before = KernelTermExport::machine_export_count();
            for (a, b) in [
                (
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Old(&second),
                ),
                (
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Shared(&other),
                ),
            ] {
                assert_eq!(
                    crate::kernel::machine_operand_syntax_cmp(a, b),
                    first.cmp(&second)
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    #[test]
    fn shared_machine_fold_pointer_index_substitution_avoids_capture() {
        let _session = crate::kernel::VerificationSession::enter();
        let free = Variable(991121);
        let acc = Variable(991122);
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::var(free)),
            initial: Box::new(OldMachineTerm::var(acc)),
            accumulator: acc,
            item: Variable(991123),
            body: Box::new(OldMachineTerm::add(
                OldMachineTerm::var(free),
                OldMachineTerm::var(acc),
            )),
        };
        let replacement = OldMachineTerm::var(acc);
        let expected = crate::kernel::reasoning::substitute_bitvector_variable(
            &native,
            free,
            &crate::kernel::proof::term_rewrite::written_replacement_root(&replacement),
        );
        let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let offset = AddressOffset::int32_scaled(
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap(),
            4,
        );
        let before = KernelTermExport::machine_export_count();
        let result = crate::kernel::reasoning::substitute_bitvector_variable_in_pointer_offset(
            &offset.clone(),
            free,
            &crate::kernel::proof::term_rewrite::written_replacement_root(&replacement),
        );
        assert_eq!(KernelTermExport::machine_export_count(), before);
        let crate::kernel::OffsetView::Int32Scaled { index: value, .. } = result.view() else {
            panic!("fold index")
        };
        let expected = KernelTermImport::default().machine(MachineIntegerType::Int32, &expected);
        assert_eq!(
            crate::kernel::proof::fact_keys::bitvector_folds_alpha_equivalent(
                value.shared_operand().unwrap(),
                &expected
            ),
            Some(true)
        );
    }

    #[test]
    fn machine_fold_step_preserves_free_item_in_seed() {
        let _session = crate::kernel::VerificationSession::enter();
        let accumulator = Variable(991141);
        let item = Variable(991142);
        let seed = OldMachineTerm::var(item);
        let body = OldMachineTerm::add(OldMachineTerm::var(accumulator), seed.clone());
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(2)),
            end: Box::new(OldMachineTerm::constant(3)),
            initial: Box::new(seed.clone()),
            accumulator,
            item,
            body: Box::new(body.clone()),
        };
        let fold = KernelFold::import_machine(&native).unwrap();
        let checked = fold.bounded_int32_result().unwrap();
        let expected = OldMachineTerm::add(seed.clone(), OldMachineTerm::constant(2));
        assert_eq!(KernelTermExport::machine(&checked).unwrap(), expected);
        assert_eq!(
            crate::kernel::KernelFold::checked_machine_word(
                OldMachineTerm::constant(2),
                OldMachineTerm::constant(3),
                seed,
                accumulator,
                item,
                body,
            ),
            expected
        );
    }

    #[test]
    fn common_machine_fold_checking_preserves_concrete_evaluation() {
        let _session = crate::kernel::VerificationSession::enter();
        let accumulator = Variable(991101);
        let item = Variable(991102);
        let body = OldMachineTerm::add(OldMachineTerm::var(accumulator), OldMachineTerm::var(item));
        for (start, end) in [(0, 0), (0, 1), (0, 4), (4, 0), ((-2_i32) as u32, 1)] {
            let native = OldMachineTerm::RangeFold {
                start: Box::new(OldMachineTerm::constant(start)),
                end: Box::new(OldMachineTerm::constant(end)),
                initial: Box::new(OldMachineTerm::constant(7)),
                accumulator,
                item,
                body: Box::new(body.clone()),
            };
            let fold = KernelFold::import_machine(&native).unwrap();
            let before = KernelTermExport::machine_export_count();
            let result = fold.simplify_machine().unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), before);
            let sum =
                (start as i32..end as i32).fold(7u32, |acc, item| acc.wrapping_add(item as u32));
            let expected = OldMachineTerm::constant(sum);
            assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
        }
    }

    #[test]
    fn machine_fold_observations_keep_opaque_endpoint_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::PureFunctionApplication {
                name: "fold_end".into(),
                arguments: vec![OldMachineTerm::var(Variable(991111))],
            }),
            initial: Box::new(OldMachineTerm::constant(0)),
            accumulator: Variable(991112),
            item: Variable(991113),
            body: Box::new(OldMachineTerm::var(Variable(991112))),
        };
        let first = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let second = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let before = KernelTermExport::machine_export_count();
        let observe = |root| {
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap()
        };
        assert_eq!(observe(first.clone()), observe(second.clone()));
        assert!(crate::kernel::shared_machine_syntax_equal(&first, &second));
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn integer_fold_producer_retains_common_children_and_scoped_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let acc = Variable(970001);
        let item = Variable(970002);
        let free = Variable(970003);
        let body = IntegerTerm::Add(
            IntegerTerm::Variable(acc).into(),
            IntegerTerm::Variable(free).into(),
        );
        let body_shared: SharedIntegerTerm = body.clone().into();
        let body_root = KernelTermImport::default().integer(&body_shared);
        let value = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::Variable(Variable(970004)).into(),
            },
            IntegerTerm::Variable(acc),
            acc,
            item,
            body,
        );
        let root = KernelTermImport::default().integer(&value.clone().into());
        let KernelTermNode::Fold(fold) = root.node() else {
            panic!("Integer fold kept as legacy payload")
        };
        assert_eq!(fold.arguments[3], body_root);
        assert_eq!(
            KernelTermExport::default().integer(&root).unwrap().as_ref(),
            &value
        );
        let mut variables = std::collections::BTreeSet::new();
        crate::kernel::reasoning::collect_integer_free_variables(&value, &mut variables);
        assert!(
            variables.contains(&acc),
            "initial value is outside body binders"
        );
        assert!(variables.contains(&free));
        assert!(!variables.contains(&item));
    }
    #[test]
    fn opaque_integer_fold_endpoints_keep_their_existing_observation_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = OldMachineTerm::PureFunctionApplication {
            name: "opaque_fold_bound".into(),
            arguments: vec![OldMachineTerm::var(Variable(990001))],
        };
        let endpoint = SharedIntegerRangeEndpoint::intern(call.clone());
        assert!(endpoint.machine_operand().shared_operand().is_none());
        let input = KernelFold::import_endpoint(MachineIntegerType::UInt64, &endpoint);
        assert!(std::ptr::eq(
            input.retained_machine_input().unwrap(),
            endpoint.value(),
        ));
        let produce = |end| {
            IntegerTerm::range_fold(
                IntegerRangeFoldIndex::UInt64 {
                    start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0)),
                    end,
                },
                IntegerTerm::constant_i64(0),
                Variable(990002),
                Variable(990003),
                IntegerTerm::Variable(Variable(990002)),
            )
        };
        let first = produce(endpoint);
        let second = produce(SharedIntegerRangeEndpoint::intern(call));
        let first_root = KernelTermImport::default().integer(&first.into());
        let second_root = KernelTermImport::default().integer(&second.into());
        assert_eq!(first_root, second_root);
        let changed = produce(SharedIntegerRangeEndpoint::intern(
            OldMachineTerm::PureFunctionApplication {
                name: "opaque_fold_bound".into(),
                arguments: vec![OldMachineTerm::var(Variable(990004))],
            },
        ));
        assert_ne!(
            first_root,
            KernelTermImport::default().integer(&changed.into())
        );
    }
}
