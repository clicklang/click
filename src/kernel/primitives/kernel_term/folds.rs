//! Typed fold payloads with common expression children.
//! Bounds and initial value are outside the two binders; only the body is in
//! their scope. Construction reads no facts and performs no fold reduction.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum KernelFoldIndex {
    Int32,
    UInt64,
    Integer,
}

impl KernelFoldIndex {
    pub fn ty(self) -> KernelType {
        match self {
            Self::Int32 => KernelType::machine_integer(MachineIntegerType::Int32),
            Self::UInt64 => KernelType::machine_integer(MachineIntegerType::UInt64),
            Self::Integer => KernelType::Integer,
        }
    }
}

/// A shallow payload: expression children are common handles, not native
/// expression trees. Exact binder identities remain distinct from alpha keys.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelFold(FoldParts);

/// The validated parts remain readable for visitors, but replacing a child
/// or a binder goes through the fold's own formation rules.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct FoldParts {
    pub index: KernelFoldIndex,
    pub accumulator: Variable,
    pub item: Variable,
    /// Start, end, initial value, body, in that order.
    pub arguments: [KernelTerm; 4],
    /// The accumulator's and item's written names, kept from the fold's
    /// lowering for raising. They take no part in identity or interning.
    pub names: FoldBinderNames,
}

impl std::ops::Deref for KernelFold {
    type Target = FoldParts;
    fn deref(&self) -> &FoldParts {
        &self.0
    }
}

enum Int32FoldBody {
    Accumulator,
    Item,
    Literal,
}

impl KernelFold {
    /// Typed declarations introduced after the endpoints and initial value.
    /// Equal variable numbers in different domains are different binders.
    pub(in crate::kernel) fn body_binders(&self) -> [(Variable, KernelType); 2] {
        [
            (self.accumulator, self.result_type().clone()),
            (self.item, self.index.ty()),
        ]
    }

    pub fn new(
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
        if accumulator == item && arguments[2].ty() == &index.ty() {
            return Err("fold accumulator and item must be distinct binders in the same domain");
        }
        Ok(Self(FoldParts {
            index,
            accumulator,
            item,
            arguments,
            names: FoldBinderNames::default(),
        }))
    }

    /// A rewrite can rename the two bound variables and rewrite their
    /// body. It cannot switch between a program fold and an Integer fold.
    pub(in crate::kernel) fn rewritten(
        &self,
        accumulator: Variable,
        item: Variable,
        arguments: [KernelTerm; 4],
    ) -> Option<Self> {
        if arguments[2].ty() != self.result_type() {
            return None;
        }
        Self::new(self.index, accumulator, item, arguments)
            .ok()
            .map(|fold| fold.with_names(self.names.clone()))
    }

    pub(in crate::kernel) fn with_arguments(&self, arguments: [KernelTerm; 4]) -> Option<Self> {
        self.rewritten(self.accumulator, self.item, arguments)
    }

    /// This fold with the accumulator and item spelled as written.
    pub fn with_names(mut self, names: FoldBinderNames) -> Self {
        self.0.names = names;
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
        let reduced = crate::kernel::memory_history::map_machine_root(
            root,
            |node| Some(node.clone()),
            crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
            |node| node.has_machine_folds() && !matches!(node.node(), KernelTermNode::Fold(_)),
            |node| {
                Ok(match node.node() {
                    KernelTermNode::Fold(fold) => fold.bounded_int32_result(),
                    _ => None,
                })
            },
            |guard| Some(guard.clone()),
            reads,
        )?;
        (reduced != *root).then_some(reduced)
    }

    fn literal_machine_bounds(&self) -> Option<(i32, i32)> {
        let bound = |root: &KernelTerm| Some(root.machine_literal()?.word32()? as i32);
        Some((bound(&self.arguments[0])?, bound(&self.arguments[1])?))
    }

    /// Existing machine fold evaluation, used only by checking. Construction
    /// and lowering keep a symbolic fold unchanged.
    pub fn simplify_machine(&self) -> Option<KernelTerm> {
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
            value = crate::kernel::memory_history::map_machine_root(
                &result,
                |node| Some(node.clone()),
                crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
                |node| !matches!(node.node(), KernelTermNode::Fold(_)),
                |_| Ok(None),
                |guard| Some(guard.clone()),
                &mut std::collections::HashMap::new(),
            )?;
        }
        Some(value)
    }

    pub fn into_term(self) -> KernelTerm {
        KernelTerm::intern(self.result_type().clone(), KernelTermNode::Fold(self))
    }

    pub fn result_type(&self) -> &KernelType {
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

    /// All four inputs already have handles. A rule inspecting a fold
    /// needs neither an Integer output nor an exported body.
    pub fn integer_parts(&self) -> Result<IntegerFoldNode, &'static str> {
        if self.result_type() != &KernelType::Integer {
            return Err("expected Integer fold result");
        }
        let [start, end, initial, body] = &self.arguments;
        let integer = |arg: &KernelTerm| {
            SharedIntegerTerm::from_operand(arg).ok_or("expected Integer kernel term")
        };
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
                start: integer(start)?,
                end: integer(end)?,
            },
        };
        Ok(IntegerFoldNode {
            index,
            initial: integer(initial)?,
            accumulator: self.accumulator,
            item: self.item,
            body: integer(body)?,
        })
    }

    // A caller asking specifically for the native Integer output.
    pub(crate) fn integer_compatibility(&self) -> Result<IntegerTerm, &'static str> {
        let IntegerFoldNode {
            index,
            initial,
            accumulator,
            item,
            body,
        } = self.integer_parts()?;
        Ok(IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fold_payload_roundtrips_preserve_ranges_binders_and_unreduced_bodies() {
        let start = SharedIntegerRangeEndpoint::from_shared(crate::kernel::test_terms::int32_var(
            Variable(10),
        ))
        .unwrap();
        let end = crate::kernel::test_terms::int32_fold_endpoint(0);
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
            let exports = KernelTermExport::machine_export_count();
            let common =
                KernelFold::import_integer(&mut KernelTermImport::default(), &native).unwrap();
            let root = common.clone().into_term();
            let before = crate::omt_census::conversion_count();
            let key = root.integer_exact_key().unwrap();
            assert_eq!(crate::omt_census::conversion_count(), before);
            assert!(!root.has_cached_native_argument());
            assert_eq!(key, native.shallow_key());
            assert_eq!(common.integer_compatibility().unwrap(), native);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(common.result_type(), &KernelType::Integer);
            assert!(StoredMachineTerm::from_root(common.clone().into_term()).is_none());
            let changed = common
                .rewritten(common.accumulator, Variable(13), common.arguments.clone())
                .unwrap();
            assert_ne!(common, changed);
        }
        use crate::kernel::test_terms::{int32_literal, int32_var};
        let exports = KernelTermExport::machine_export_count();
        let args = [
            int32_literal(9),
            int32_literal(2),
            int32_literal(7),
            int32_var(Variable(11)),
        ];
        let common = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(11),
            Variable(12),
            args.clone(),
        )
        .unwrap();
        let root = common.clone().into_term();
        let (accumulator, item, inputs) = MachineOperandView::Shared(&root).fold().unwrap();
        assert_eq!((accumulator, item), (Variable(11), Variable(12)));
        let restored = inputs.map(|input| {
            let MachineOperandView::Shared(term) = input;
            term.clone()
        });
        assert_eq!(restored, args);
        assert_eq!(
            KernelFold::new(KernelFoldIndex::Int32, accumulator, item, restored)
                .unwrap()
                .into_term(),
            root
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(common.integer_compatibility().is_err());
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
    fn fold_rewriting_preserves_the_index_result_and_binder_scopes() {
        let _session = crate::kernel::VerificationSession::enter();
        let bound = KernelTerm::int32_literal(0);
        let word = KernelTerm::int32_literal(1);
        let integer = KernelTerm::integer_literal(1.into());
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(2),
            Variable(3),
            [bound.clone(), bound.clone(), word.clone(), word],
        )
        .unwrap();
        assert!(
            fold.rewritten(Variable(2), Variable(2), fold.arguments.clone())
                .is_none()
        );
        assert!(
            fold.with_arguments([
                bound.clone(),
                bound.clone(),
                integer.clone(),
                integer.clone()
            ])
            .is_none()
        );
        // Equal identities in separate numeric domains denote distinct binders.
        assert!(
            KernelFold::new(
                KernelFoldIndex::Int32,
                Variable(2),
                Variable(2),
                [bound.clone(), bound, integer.clone(), integer]
            )
            .is_ok()
        );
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
    use crate::kernel::test_terms::*;

    #[test]
    fn fold_syntax_order_preserves_conditional_bodies() {
        use std::cmp::Ordering::{Equal, Greater, Less};
        let _session = crate::kernel::VerificationSession::enter();
        let make = |guard, branch| {
            int32_fold_node(
                int32_literal(0),
                int32_variable(991131),
                int32_literal(0),
                Variable(991132),
                Variable(991133),
                int32_if(
                    &crate::kernel::StoredConditionTerm::variable(Variable(guard)),
                    int32_variable(branch),
                    int32_variable(991132),
                ),
            )
        };
        let first = make(991134, 991135);
        for (second, expected) in [
            (make(991134, 991135), Equal),
            (make(991136, 991135), Less),
            (make(991134, 991137), Less),
            (make(991133, 991135), Greater),
        ] {
            let before = KernelTermExport::machine_export_count();
            assert_eq!(
                crate::kernel::machine_operand_syntax_cmp(view(&first), view(&second)),
                expected
            );
            assert_eq!(
                crate::kernel::machine_operand_syntax_cmp(view(&second), view(&first)),
                expected.reverse()
            );
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    #[test]
    fn shared_machine_fold_pointer_index_substitution_avoids_capture() {
        let _session = crate::kernel::VerificationSession::enter();
        let free = Variable(991121);
        let acc = Variable(991122);
        use crate::kernel::test_terms::{int32_literal, int32_range_fold, int32_sum, int32_var};
        let item = Variable(991123);
        let fold = |binder, outer| {
            int32_range_fold(
                binder,
                item,
                [
                    int32_literal(0),
                    int32_var(outer),
                    int32_var(acc),
                    int32_sum(int32_var(outer), int32_var(binder)),
                ],
            )
        };
        let root = fold(acc, free);
        let expected = fold(Variable(991124), acc);
        let replacement = crate::kernel::proof::term_rewrite::machine_variable_root(acc);
        let offset = AddressOffset::int32_scaled(
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap(),
            4,
        );
        let before = KernelTermExport::machine_export_count();
        let result = crate::kernel::reasoning::substitute_bitvector_variable_in_pointer_offset(
            &offset.clone(),
            free,
            &replacement,
        );
        assert_eq!(KernelTermExport::machine_export_count(), before);
        let crate::kernel::OffsetView::Int32Scaled { index: value, .. } = result.view() else {
            panic!("fold index")
        };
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
        let seed = int32_var(item);
        let body = int32_add(int32_var(accumulator), seed.clone());
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            accumulator,
            item,
            [int32_literal(2), int32_literal(3), seed.clone(), body],
        )
        .unwrap();
        let expected = int32_add(seed, int32_literal(2));
        let before = KernelTermExport::machine_export_count();
        assert_eq!(fold.bounded_int32_result(), Some(expected.clone()));
        assert_eq!(fold.simplify_machine(), Some(expected));
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn common_machine_fold_checking_preserves_concrete_evaluation() {
        let _session = crate::kernel::VerificationSession::enter();
        let accumulator = Variable(991101);
        let item = Variable(991102);
        let body = int32_add(int32_var(accumulator), int32_var(item));
        for (start, end, sum) in [
            (0, 0, 7),
            (0, 1, 7),
            (0, 4, 13),
            (4, 0, 7),
            ((-2_i32) as u32, 1, 4),
        ] {
            let fold = KernelFold::new(
                KernelFoldIndex::Int32,
                accumulator,
                item,
                [
                    int32_literal(start),
                    int32_literal(end),
                    int32_literal(7),
                    body.clone(),
                ],
            )
            .unwrap();
            let before = KernelTermExport::machine_export_count();
            assert_eq!(fold.simplify_machine(), Some(int32_literal(sum)));
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    #[test]
    fn machine_fold_observations_keep_opaque_endpoint_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let make = |id| {
            int32_fold_node(
                int32_literal(0),
                KernelTerm::written_word_call(
                    MachineIntegerType::Int32,
                    "fold_end".into(),
                    [WrittenWordSlot::from(stored(int32_variable(id)))],
                ),
                int32_literal(0),
                Variable(991112),
                Variable(991113),
                int32_variable(991112),
            )
        };
        let first = make(991111);
        let second = make(991111);
        let different = make(991114);
        let before = KernelTermExport::machine_export_count();
        let observe = |root| {
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap()
        };
        assert_eq!(observe(first.clone()), observe(second.clone()));
        assert_ne!(observe(first.clone()), observe(different));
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
        let exports = KernelTermExport::machine_export_count();
        let observe = |id| {
            let variable = crate::kernel::test_terms::int32_variable(id);
            let input = KernelTerm::written_word_call(
                MachineIntegerType::Int32,
                "opaque_fold_bound".into(),
                [WrittenWordSlot::rewritten_argument(variable).unwrap()],
            );
            let observation =
                SharedMachineIntegerTerm::from_retained_input(MachineIntegerType::Int32, &input)
                    .unwrap();
            let (_, supplied) = input.node().written_word_slots().unwrap();
            let (_, retained) = observation.written_call_parts().unwrap();
            assert!(std::ptr::eq(supplied, retained));
            SharedIntegerRangeEndpoint::from_shared(KernelTerm::machine_observation_leaf(
                MachineIntegerType::UInt64,
                observation,
            ))
            .unwrap()
        };
        let endpoint = observe(990001);
        assert!(endpoint.machine_operand().shared_operand().is_none());
        let input = KernelFold::import_endpoint(MachineIntegerType::UInt64, &endpoint);
        assert!(std::ptr::eq(
            input.retained_observation_producer(),
            endpoint.machine_operand().producer(),
        ));
        let produce = |end| {
            IntegerTerm::range_fold(
                IntegerRangeFoldIndex::UInt64 {
                    start: crate::kernel::test_terms::int32_fold_endpoint(0),
                    end,
                },
                IntegerTerm::constant_i64(0),
                Variable(990002),
                Variable(990003),
                IntegerTerm::Variable(Variable(990002)),
            )
        };
        let first = produce(endpoint);
        let second = produce(observe(990001));
        let first_root = KernelTermImport::default().integer(&first.into());
        let second_root = KernelTermImport::default().integer(&second.into());
        assert_eq!(first_root, second_root);
        let changed = produce(observe(990004));
        assert_ne!(
            first_root,
            KernelTermImport::default().integer(&changed.into())
        );
        assert!(!input.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
