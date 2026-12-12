//! Structural correspondence of shared operands. Cache only syntax and the
//! read/variable leaf pairs left to check; registry lookups and proof authority stay
//! with the caller and are never cached here.
use super::*;
use crate::persistent::PersistentMap;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum CorrespondencePolicy {
    LoadAtoms,
    ConditionLoads,
    // Only a 32-bit ring-operator path may frame changed read states.
    MemoryState(bool),
}

type Key = (MachineIntegerType, CorrespondencePolicy, u64, u64);
type Pairs = PersistentMap<(u64, u64), (KernelTerm, KernelTerm)>;
thread_local! {
    static PAIRS: std::cell::RefCell<HashMap<Key, Option<Pairs>>> = Default::default();
}

pub(super) fn clear() {
    PAIRS.with(|pairs| pairs.borrow_mut().clear());
}

pub(crate) fn shared_operand_leaf_pairs(
    format: MachineIntegerType,
    left: &KernelTerm,
    right: &KernelTerm,
) -> Option<Pairs> {
    shared_operand_leaf_pairs_with_policy(format, left, right, CorrespondencePolicy::LoadAtoms)
}

/// Selected condition matching also returns differing guards for the caller's
/// load authority. These are syntax pairs, never cached proof decisions.
pub(crate) fn shared_condition_operand_leaf_pairs(
    format: MachineIntegerType,
    left: &KernelTerm,
    right: &KernelTerm,
) -> Option<Pairs> {
    shared_operand_leaf_pairs_with_policy(format, left, right, CorrespondencePolicy::ConditionLoads)
}

pub(crate) fn shared_state_read_pairs(left: &KernelTerm, right: &KernelTerm) -> Option<Pairs> {
    shared_operand_leaf_pairs_with_policy(
        MachineIntegerType::Int32,
        left,
        right,
        CorrespondencePolicy::MemoryState(true),
    )
}

/// Exact native syntax equality for retained machine DAGs. No read framing,
/// registry resolution, constant evaluation, or premise lookup is permitted.
pub(crate) fn shared_machine_syntax_equal(left: &KernelTerm, right: &KernelTerm) -> bool {
    shared_operand_leaf_pairs_with_policy(
        MachineIntegerType::Int32,
        left,
        right,
        CorrespondencePolicy::MemoryState(false),
    )
    .is_some()
}

fn captured_application(term: &KernelTerm) -> Option<&SharedPureApplication> {
    if let KernelTermNode::MachineObservationInput { observation, .. } = term.node() {
        return observation.captured_machine_application();
    }
    term.captured_machine_application()
}

fn shared_operand_leaf_pairs_with_policy(
    format: MachineIntegerType,
    left: &KernelTerm,
    right: &KernelTerm,
    policy: CorrespondencePolicy,
) -> Option<Pairs> {
    use CorrespondencePolicy as P;
    use MachineOperandView::Shared as V;
    // End the borrow before a caller checks the returned load pairs: that
    // check can itself ask a structural comparison question.
    PAIRS.with(|pairs| {
        let mut pairs = pairs.borrow_mut();
        let mut pending = vec![(format, policy, left, right, false)];
        while let Some((format, policy, left, right, finish)) = pending.pop() {
            let key = (format, policy, left.id(), right.id());
            if pairs.contains_key(&key) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            if left == right {
                pairs.insert(key, Some(Pairs::default()));
                continue;
            }
            if let (Some(a), Some(b)) = (captured_application(left), captured_application(right))
                && a == b
            {
                // The existing native fallback also accepts equal application
                // keys. Keep each captured producer and its selected slots.
                pairs.insert(key, Some(Pairs::default()));
                continue;
            }
            let (a, b) = (V(left), V(right));
            if let (Some(a), Some(b)) = (a.thread_handle(), b.thread_handle()) {
                pairs.insert(key, (a == b).then(Pairs::default));
                continue;
            }
            // A conversion is an exact leaf for correspondence. Its payload
            // and destination must agree before considering any load pairs.
            let (left_integer, right_integer) =
                (a.stored_integer_conversion(), b.stored_integer_conversion());
            if left_integer.is_some() || right_integer.is_some() {
                pairs.insert(key, (left_integer == right_integer).then(Pairs::default));
                continue;
            }
            let (left_guard, right_guard) = (a.boolean_conversion(), b.boolean_conversion());
            if left_guard.is_some() || right_guard.is_some() {
                pairs.insert(key, (left_guard == right_guard).then(Pairs::default));
                continue;
            }
            if (a.variable().is_some() || a.read().is_some())
                && (b.variable().is_some() || b.read().is_some())
            {
                let result = if let P::MemoryState(frame) = policy {
                    let same_atom = match (a.variable(), b.variable()) {
                        (Some(a), Some(b)) => a == b,
                        (None, None) => a.read_point().zip(b.read_point()).is_some_and(
                            |((a_point, a_address, a_kind), (b_point, b_address, b_kind))| {
                                a_kind == b_kind
                                    && a_point.read_key() == b_point.read_key()
                                    && a_address == b_address
                            },
                        ),
                        _ => false,
                    };
                    if same_atom {
                        Some(Pairs::default())
                    } else if frame && a.read().is_some() && b.read().is_some() {
                        Some(
                            Pairs::default().with_inserted(
                                (left.id(), right.id()),
                                (left.clone(), right.clone()),
                            ),
                        )
                    } else {
                        None
                    }
                } else {
                    Some(
                        Pairs::default()
                            .with_inserted((left.id(), right.id()), (left.clone(), right.clone())),
                    )
                };
                pairs.insert(key, result);
                continue;
            }
            // Exact retained inputs can have different producer identities
            // to preserve metadata. Numeric syntax equality relates their
            // values without replacing either payload or consulting facts.
            if let (Some(a), Some(b)) = (
                left.machine_conversion_leaf(),
                right.machine_conversion_leaf(),
            ) {
                let equal = a == b
                    || match (a, b) {
                        (
                            OldMachineTerm::ClickFunctionApplication {
                                name: an,
                                arguments: aa,
                                ..
                            },
                            OldMachineTerm::ClickFunctionApplication {
                                name: bn,
                                arguments: ba,
                                ..
                            },
                        ) if an == bn => {
                            SharedPureApplication::identity_for(an, aa)
                                == SharedPureApplication::identity_for(bn, ba)
                        }
                        _ => false,
                    };
                pairs.insert(key, equal.then(Pairs::default));
                continue;
            }
            if matches!(left.node(), KernelTermNode::FloatConvert { .. })
                || matches!(right.node(), KernelTermNode::FloatConvert { .. })
            {
                let equal = match (left.node(), right.node()) {
                    (
                        KernelTermNode::FloatConvert {
                            source: a,
                            destination: at,
                            operand: av,
                        },
                        KernelTermNode::FloatConvert {
                            source: b,
                            destination: bt,
                            operand: bv,
                        },
                    ) => {
                        a == b
                            && at == bt
                            && super::observation_identity::normalize(av)
                                == super::observation_identity::normalize(bv)
                    }
                    _ => false,
                };
                pairs.insert(key, equal.then(Pairs::default));
                continue;
            }
            if a.word_call().is_some()
                || b.word_call().is_some()
                || a.fold().is_some()
                || b.fold().is_some()
                || a.is_match()
                || b.is_match()
            {
                pairs.insert(
                    key,
                    machine_operand_syntax_cmp(a, b)
                        .is_eq()
                        .then(Pairs::default),
                );
                continue;
            }
            if let (Some(a), Some(b)) = (a.literal(), b.literal()) {
                if matches!(policy, P::MemoryState(_)) {
                    pairs.insert(key, (a == b).then(Pairs::default));
                    continue;
                }
                let a = format.constant_from_term(&a);
                let b = format.constant_from_term(&b);
                pairs.insert(
                    key,
                    a.zip(b)
                        .filter(|(a, b)| a.bits() == b.bits())
                        .map(|_| Pairs::default()),
                );
                continue;
            }
            let children = if let (Some((af, ao, [al, ar])), Some((bf, bo, [bl, br]))) =
                (a.binary(), b.binary())
            {
                let child_policy = match policy {
                    P::MemoryState(frame) => P::MemoryState(
                        frame
                            && af.format().bits() == 32
                            && matches!(
                                ao,
                                crate::kernel::MachineBinaryOp::Add
                                    | crate::kernel::MachineBinaryOp::Subtract
                                    | crate::kernel::MachineBinaryOp::Multiply
                            ),
                    ),
                    P::LoadAtoms | P::ConditionLoads => policy,
                };
                (af == bf && ao == bo)
                    .then_some(vec![(af, child_policy, al, bl), (af, child_policy, ar, br)])
            } else if let (Some((af, ao, av)), Some((bf, bo, bv))) = (a.unary(), b.unary()) {
                (af == bf && ao == bo).then_some(vec![(
                    af,
                    match policy {
                        P::MemoryState(_) => P::MemoryState(false),
                        P::LoadAtoms | P::ConditionLoads => policy,
                    },
                    av,
                    bv,
                )])
            } else if let (Some((ae, af, at, av)), Some((be, bf, bt, bv))) = (a.cast(), b.cast()) {
                (ae == be && af == bf && at == bt).then_some(vec![(
                    af,
                    match policy {
                        P::MemoryState(_) => P::MemoryState(false),
                        P::LoadAtoms | P::ConditionLoads => policy,
                    },
                    av,
                    bv,
                )])
            } else if let (Some((ac, [al, ar])), Some((bc, [bl, br]))) =
                (a.conditional_view(), b.conditional_view())
            {
                let child_policy = if matches!(policy, P::ConditionLoads) {
                    policy
                } else {
                    P::MemoryState(false)
                };
                (matches!(policy, P::ConditionLoads) || ac.syntax_equal(bc)).then_some(vec![
                    (format, child_policy, al, bl),
                    (format, child_policy, ar, br),
                ])
            } else {
                None
            };
            let Some(children) = children else {
                pairs.insert(key, None);
                continue;
            };
            // A shared root that retains an old-form conditional exposes
            // old-form arms. Only shared operands are paired here, so such
            // arms correspond to nothing, as differing shapes do.
            let Some(children) = children
                .into_iter()
                .map(|(format, policy, a, b)| match (a, b) {
                    (V(a), V(b)) => Some((format, policy, a, b)),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()
            else {
                pairs.insert(key, None);
                continue;
            };
            if !finish {
                pending.push((format, policy, left, right, true));
                pending.extend(children.into_iter().map(|(f, p, a, b)| (f, p, a, b, false)));
                continue;
            }
            let mut initial = Pairs::default();
            if matches!(policy, P::ConditionLoads)
                && let (
                    KernelTermNode::MachineIf { arguments: a },
                    KernelTermNode::MachineIf { arguments: b },
                ) = (left.node(), right.node())
                && a[0] != b[0]
            {
                initial =
                    initial.with_inserted((a[0].id(), b[0].id()), (a[0].clone(), b[0].clone()));
            }
            let mut result = Some(initial);
            for (format, child_policy, a, b) in children {
                let Some(child) = &pairs[&(format, child_policy, a.id(), b.id())] else {
                    result = None;
                    break;
                };
                let current = result.as_mut().expect("matching prefix");
                if current.shares_root_with(child) {
                    continue;
                }
                let (large, small) = if current.len() >= child.len() {
                    (&*current, child)
                } else {
                    (child, &*current)
                };
                let mut combined = large.clone();
                for (key, pair) in small.iter() {
                    crate::instrumentation::record_deterministic_work(1);
                    combined = combined.with_inserted(*key, pair.clone());
                }
                *current = combined;
            }
            pairs.insert(key, result);
        }
        pairs[&(format, policy, left.id(), right.id())].clone()
    })
}

/// Native syntax order over retained operands. Used only where an existing
/// explicit candidate list promises native ordering; never as a hot index key.
pub(crate) fn machine_operand_syntax_cmp(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> std::cmp::Ordering {
    use crate::kernel::execution_value::storage_keys::{AlgebraicStorageKey, algebraic_for_root};
    use MachineOperandView as V;
    use std::cmp::Ordering;
    // The first four native discriminants. Their fields are compared in
    // declaration order. All other families follow both arithmetic operators.
    #[derive(Eq, PartialEq, Ord, PartialOrd)]
    enum Prefix {
        Literal(MachineIntegerType, u128),
        Variable(Variable),
        Binary(MachineBinaryOp, MachineIntegerType),
        Unary(MachineIntegerType, MachineUnaryOp),
        Other,
    }
    fn prefix(view: V<'_>) -> Prefix {
        match view.written_leaf() {
            Some(WrittenMachineLeaf::Literal(format, bits)) => Prefix::Literal(format, bits),
            Some(WrittenMachineLeaf::Variable(variable)) => Prefix::Variable(variable),
            Some(WrittenMachineLeaf::ThreadHandle(_)) => Prefix::Other,
            None => {
                if let Some((format, op, _)) = view.binary() {
                    Prefix::Binary(op, format)
                } else if let Some((format, op, _)) = view.unary() {
                    Prefix::Unary(format, op)
                } else {
                    Prefix::Other
                }
            }
        }
    }
    // The written word's discriminant order.
    // A mixed-family comparison needs only this tag, even for a deep cast or
    // conditional. In-family comparisons below preserve written field order.
    #[derive(Eq, PartialEq, Ord, PartialOrd)]
    enum Family {
        Literal,
        Variable,
        Binary,
        Unary,
        Conditional,
        Fold,
        WordCall,
        ClickCall,
        Match,
        Read,
        Address,
        IntegerConversion,
        Cast,
        FloatArithmetic,
        BooleanCast,
        SharedLeaf,
        Count,
    }

    fn native_family(word: &OldMachineTerm) -> Family {
        match word {
            OldMachineTerm::If { .. } => Family::Conditional,
            OldMachineTerm::RangeFold { .. } => Family::Fold,
            OldMachineTerm::PureFunctionApplication { .. } => Family::WordCall,
            OldMachineTerm::ClickFunctionApplication { .. } => Family::ClickCall,
            OldMachineTerm::AlgebraicMatch { .. } => Family::Match,
            OldMachineTerm::MemoryLoad(..) => Family::Read,
            OldMachineTerm::IntegerAddress(..) => Family::Address,
            OldMachineTerm::IntegerToMachine { .. } => Family::IntegerConversion,
            OldMachineTerm::Cast { .. } => Family::Cast,
            OldMachineTerm::FloatArithmetic(_) => Family::FloatArithmetic,
            OldMachineTerm::BoolCast { .. } => Family::BooleanCast,
            OldMachineTerm::SharedLeaf(_) => Family::SharedLeaf,
            OldMachineTerm::PureApplicationCount(_) => Family::Count,
            OldMachineTerm::RetainedLiteral(_) => Family::Literal,
            OldMachineTerm::RetainedVariable(_) => Family::Variable,
            OldMachineTerm::RetainedBinary { .. } => Family::Binary,
            OldMachineTerm::RetainedUnary(_) => Family::Unary,
        }
    }

    fn retained_family(view: V<'_>) -> Option<Family> {
        if let V::Old(word) = view {
            return Some(native_family(word));
        }
        if view.conditional_view().is_some() {
            Some(Family::Conditional)
        } else if view.fold().is_some() {
            Some(Family::Fold)
        } else if view.word_call().is_some() {
            Some(Family::WordCall)
        } else if view.is_match() {
            Some(Family::Match)
        } else if view.integer_conversion().is_some() {
            Some(Family::IntegerConversion)
        } else if view.cast().is_some() {
            Some(Family::Cast)
        } else if view.boolean_conversion().is_some() {
            Some(Family::BooleanCast)
        } else {
            None
        }
    }

    fn native(view: V<'_>) -> std::borrow::Cow<'_, OldMachineTerm> {
        if let V::Shared(root) = view
            && matches!(root.node(), KernelTermNode::FloatConvert { .. })
        {
            return std::borrow::Cow::Owned(
                crate::kernel::KernelTermExport::machine(root).expect("machine syntax"),
            );
        }
        view.literal()
            .map(std::borrow::Cow::Owned)
            .or_else(|| view.read_source())
            .expect("retained native leaf")
    }

    fn scrutinee_key(view: V<'_>) -> AlgebraicStorageKey {
        match view {
            V::Old(OldMachineTerm::AlgebraicMatch { scrutinee, .. }) => {
                AlgebraicStorageKey::native(scrutinee)
            }
            V::Shared(root) if let KernelTermNode::Match(matched) = root.node() => {
                algebraic_for_root(&matched.arguments[0])
            }
            _ => unreachable!("machine match scrutinee"),
        }
    }

    fn match_arm<'a>(
        view: V<'a>,
        index: usize,
    ) -> Option<(
        &'a str,
        impl Iterator<Item = AlgebraicStorageKey> + 'a,
        V<'a>,
    )> {
        let (variant, written, retained, body) = match view {
            V::Old(OldMachineTerm::AlgebraicMatch { arms, .. }) => {
                let arm = arms.get(index)?;
                (
                    &arm.variant,
                    arm.bindings.as_slice(),
                    &[][..],
                    V::Old(&arm.body),
                )
            }
            V::Shared(root) if let KernelTermNode::Match(matched) = root.node() => {
                let arm = matched.arms.get(index)?;
                (
                    &arm.variant,
                    &[][..],
                    arm.bindings.as_slice(),
                    V::Shared(&matched.arguments[index + 1]),
                )
            }
            _ => unreachable!("machine match arm"),
        };
        let bindings = written
            .iter()
            .map(AlgebraicStorageKey::native_field)
            .chain(retained.iter().map(AlgebraicStorageKey::field));
        Some((variant, bindings, body))
    }

    enum Task<'a, 'b> {
        Pair(V<'a>, V<'b>),
        MatchArms(V<'a>, V<'b>, usize),
        Order(Ordering),
    }
    let mut pending = vec![Task::Pair(left, right)];
    let mut seen = std::collections::HashSet::new();
    while let Some(task) = pending.pop() {
        let (a, b) = match task {
            Task::Order(order) if !order.is_eq() => return order,
            Task::Order(_) => continue,
            Task::MatchArms(left, right, index) => {
                let left_arm = match_arm(left, index);
                let right_arm = match_arm(right, index);
                let length_order = left_arm.is_some().cmp(&right_arm.is_some());
                let (Some((lv, lb, lbody)), Some((rv, rb, rbody))) = (left_arm, right_arm) else {
                    if !length_order.is_eq() {
                        return length_order;
                    }
                    continue;
                };
                crate::instrumentation::record_deterministic_work(1);
                let order = lv.cmp(rv).then_with(|| lb.cmp(rb));
                if !order.is_eq() {
                    return order;
                }
                pending.push(Task::MatchArms(left, right, index + 1));
                (lbody, rbody)
            }
            Task::Pair(a, b) => (a, b),
        };
        crate::instrumentation::record_deterministic_work(1);
        if let (V::Old(a), V::Old(b)) = (a, b) {
            let order = a.cmp(b);
            if !order.is_eq() {
                return order;
            }
            continue;
        }
        if let (V::Shared(a), V::Shared(b)) = (a, b)
            && (a == b || !seen.insert((a.id(), b.id())))
        {
            continue;
        }
        // ReadPoint has no written equality or ordering contribution.
        // LoadCell orders by its Load, followed by the read kind.
        if let (Some(left), Some(right)) = (a.held_read_identity(), b.held_read_identity()) {
            let order = left.cmp(&right);
            if !order.is_eq() {
                return order;
            }
            continue;
        }
        let (left_prefix, right_prefix) = (prefix(a), prefix(b));
        let order = left_prefix.cmp(&right_prefix);
        if !order.is_eq() {
            return order;
        }
        match left_prefix {
            Prefix::Binary(..) => {
                let (_, _, [al, ar]) = a.binary().unwrap();
                let (_, _, [bl, br]) = b.binary().unwrap();
                pending.push(Task::Pair(ar, br));
                pending.push(Task::Pair(al, bl));
                continue;
            }
            Prefix::Unary(..) => {
                pending.push(Task::Pair(a.unary().unwrap().2, b.unary().unwrap().2));
                continue;
            }
            Prefix::Literal(..) | Prefix::Variable(_) => continue,
            Prefix::Other => {}
        }
        if let (Some((at, av)), Some((bt, bv))) =
            (a.stored_integer_conversion(), b.stored_integer_conversion())
        {
            let order = av.cmp(&bv).then(at.cmp(&bt));
            if !order.is_eq() {
                return order;
            }
            continue;
        }
        if let (Some((at, av)), Some((bt, bv))) = (a.boolean_conversion(), b.boolean_conversion()) {
            let order = at.cmp(&bt).then(av.cmp(&bv));
            if !order.is_eq() {
                return order;
            }
            continue;
        }
        if let (Some((ag, [at, ae])), Some((bg, [bt, be]))) =
            (a.conditional_view(), b.conditional_view())
        {
            let order = ag.stored_field().cmp(&bg.stored_field());
            if !order.is_eq() {
                return order;
            }
            pending.push(Task::Pair(ae, be));
            pending.push(Task::Pair(at, bt));
            continue;
        }
        if let (Some((an, aa)), Some((bn, ba))) = (a.word_call(), b.word_call()) {
            let order = an.cmp(bn);
            if !order.is_eq() {
                return order;
            }
            pending.push(Task::Order(aa.len().cmp(&ba.len())));
            pending.extend(
                aa.iter()
                    .zip(ba.iter())
                    .rev()
                    .map(|(a, b)| Task::Pair(a, b)),
            );
            continue;
        }
        if a.is_match() && b.is_match() {
            let order = scrutinee_key(a).cmp(&scrutinee_key(b));
            if !order.is_eq() {
                return order;
            }
            pending.push(Task::MatchArms(a, b, 0));
            continue;
        }
        if let (Some((aa, ai, ac)), Some((ba, bi, bc))) = (a.fold(), b.fold()) {
            // Native field order: bounds, initial, binder identities, body.
            pending.push(Task::Pair(ac[3], bc[3]));
            pending.push(Task::Order(aa.cmp(&ba).then(ai.cmp(&bi))));
            for i in (0..3).rev() {
                pending.push(Task::Pair(ac[i], bc[i]));
            }
            continue;
        }
        if let (Some((ae, af, at, av)), Some((be, bf, bt, bv))) = (a.cast(), b.cast()) {
            let order = ae.cmp(&be);
            if !order.is_eq() {
                return order;
            }
            pending.push(Task::Order(af.cmp(&bf).then(at.cmp(&bt))));
            pending.push(Task::Pair(av, bv));
            continue;
        }
        let a_family = retained_family(a);
        let b_family = retained_family(b);
        let order = match (a_family, b_family) {
            (Some(left), Some(right)) if left != right => left.cmp(&right),
            (Some(left), None) => {
                let b = native(b);
                left.cmp(&native_family(&b)).then_with(|| native(a).cmp(&b))
            }
            (None, Some(right)) => {
                let a = native(a);
                native_family(&a)
                    .cmp(&right)
                    .then_with(|| a.cmp(&native(b)))
            }
            _ => native(a).cmp(&native(b)),
        };
        if !order.is_eq() {
            return order;
        }
    }
    Ordering::Equal
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{AlgebraicValueType, KernelMatch, KernelMatchArm, KernelType, ProgramType};

    #[test]
    fn machine_read_syntax_order_uses_held_loads_without_opening_words() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let first = Address::symbolic(Variable(1_098_021));
        let second = Address::symbolic(Variable(1_098_022));
        let reads = [
            (point.clone().for_exact_read(), &first, kind),
            (point.clone().for_indexed_cell_read(), &first, kind),
            (point.clone().for_exact_read(), &second, kind),
            (point.for_exact_read(), &first, LoadKind::UInt32),
        ]
        .map(|(point, address, kind)| KernelMemoryRead::at(point, address).written_read(kind));
        let native = reads.each_ref().map(|read| read.clone().into_word());
        let retained = reads.map(|read| KernelTerm::from_owned_machine_read(format, read));
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            native[0], native[1],
            "selection is not the written identity"
        );
        assert_ne!(native[0], native[2]);
        assert_ne!(native[0], native[3]);
        for (i, root) in retained.iter().enumerate() {
            let left = MachineOperandView::Shared(root);
            assert_eq!(
                left.read_kind(),
                MachineOperandView::Old(&native[i]).read_kind()
            );
            for (j, other) in retained.iter().enumerate() {
                let expected = native[i].cmp(&native[j]);
                let right = MachineOperandView::Shared(other);
                assert_eq!(machine_operand_syntax_cmp(left, right), expected);
                assert_eq!(
                    machine_operand_syntax_cmp(left, MachineOperandView::Old(&native[j])),
                    expected,
                );
                assert_eq!(
                    machine_operand_syntax_cmp(MachineOperandView::Old(&native[i]), right),
                    expected,
                );
            }
            // An owned Int64 read is its typed descriptor; the 32-bit
            // decoding of the cell keeps its written slot.
            match root.integer_read_form() {
                Some(crate::kernel::IntegerReadForm::Descriptor { .. }) => assert!(i < 3),
                Some(crate::kernel::IntegerReadForm::Slot(_, output)) => {
                    assert_eq!(i, 3);
                    assert!(output.get().is_none());
                }
                None => panic!("registered read"),
            }
            assert!(root.owned_integer_read().is_some());
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn corresponding_mixed_calls_keep_each_written_read_selection_cold() {
        use crate::kernel::{
            Address, IntegerTerm, KernelTermExport, Pointer, ProgramPoint, PureFunctionArgument,
            SymbolicMemory, VerificationSession,
        };

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let pointer = ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(1_008_017)),
            ProgramType::Int32Pointer,
        ));
        let make = |point| {
            let observation = SharedMachineIntegerTerm::intern(
                format,
                OldMachineTerm::ClickFunctionApplication {
                    name: "select_array_element".into(),
                    arguments: vec![
                        PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                        PureFunctionArgument::ArrayRef {
                            point: Some(point),
                            pointer: pointer.clone(),
                            element_type: ProgramType::Int32,
                        },
                    ],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            );
            KernelTerm::machine_observation_input(format, observation, true)
        };
        let exact = make(point.clone().for_exact_read());
        let indexed = make(point.for_indexed_cell_read());
        assert_ne!(exact, indexed);
        let exports = KernelTermExport::machine_export_count();
        assert!(shared_machine_syntax_equal(&exact, &indexed));
        for (root, exact) in [(&exact, true), (&indexed, false)] {
            let producer = captured_application(root).unwrap();
            assert_eq!(producer.name(), "select_array_element");
            let PureFunctionArgument::ArrayRef {
                point: Some(point), ..
            } = producer.argument(1)
            else {
                panic!("selected array argument");
            };
            assert_eq!(point.is_exact_read(), exact);
            assert!(!producer.has_native_call_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_conversion_order_agrees_with_the_written_word() {
        use crate::kernel::{KernelTermExport, MachineCastSpelling as S, MachineIntegerType as M};
        let _session = crate::kernel::VerificationSession::enter();
        let source = M::Int32;
        let destination = M::Int64;
        let word = KernelTerm::variable(
            KernelType::Program(source.program_type()),
            Variable(1_008_010),
        );
        let guard = KernelTerm::variable(KernelType::Bool, Variable(1_008_011));
        let other_guard = KernelTerm::variable(KernelType::Bool, Variable(1_008_012));
        let exact = KernelTerm::variable(KernelType::Integer, Variable(1_008_013));
        let other_exact = KernelTerm::variable(KernelType::Integer, Variable(1_008_014));
        let widen = |spelling, word: &KernelTerm| {
            KernelTerm::machine_cast_shared(spelling, source, destination, word.clone())
        };
        let legacy = widen(S::Int64From32, &word);
        let generic = widen(S::Generic, &word);
        let roots = [
            KernelTerm::int32_literal(0),
            word,
            legacy.clone(),
            generic.clone(),
            KernelTerm::bool_cast(destination, guard.clone()).unwrap(),
            KernelTerm::bool_cast(destination, other_guard.clone()).unwrap(),
            KernelTerm::bool_cast(source, guard.clone()).unwrap(),
            KernelTerm::integer_to_machine(destination, exact.clone()).unwrap(),
            KernelTerm::integer_to_machine(source, exact).unwrap(),
            KernelTerm::integer_to_machine(destination, other_exact).unwrap(),
            KernelTerm::machine_if_shared(destination, [guard, legacy.clone(), generic.clone()]),
            KernelTerm::machine_if_shared(destination, [other_guard, generic, legacy]),
        ];
        let reference = roots
            .each_ref()
            .map(|root| KernelTermExport::machine(root).unwrap());
        let exports = KernelTermExport::machine_export_count();
        for (left, native_left) in roots.iter().zip(&reference) {
            for (right, native_right) in roots.iter().zip(&reference) {
                let expected = native_left.cmp(native_right);
                let lhs = MachineOperandView::Shared(left);
                let rhs = MachineOperandView::Shared(right);
                assert_eq!(machine_operand_syntax_cmp(lhs, rhs), expected);
                assert_eq!(
                    machine_operand_syntax_cmp(lhs, MachineOperandView::Old(native_right)),
                    expected
                );
                assert_eq!(
                    machine_operand_syntax_cmp(MachineOperandView::Old(native_left), rhs),
                    expected
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for root in roots {
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn mixed_read_order_keeps_the_selected_memory_version() {
        use crate::kernel::{Address, KernelTermExport, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(1_008_015));
        let before = SymbolicMemory::new();
        let after = before.clone().store(
            Address::symbolic(Variable(1_008_016)),
            crate::kernel::test_terms::int32_literal_value(7),
        );
        let reads = [before, after].map(|memory| {
            let point = ProgramPoint::at(&crate::kernel::intern_memory(memory));
            KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                &point,
                &pointer,
                LoadKind::Int32,
            )
            .unwrap()
        });
        let native = reads
            .each_ref()
            .map(|read| KernelTermExport::machine(read).unwrap());
        let order = native[0].cmp(&native[1]);
        assert!(!order.is_eq());
        assert_eq!(
            machine_operand_syntax_cmp(
                MachineOperandView::Shared(&reads[0]),
                MachineOperandView::Old(&native[1])
            ),
            order,
        );
        assert_eq!(
            machine_operand_syntax_cmp(
                MachineOperandView::Old(&native[0]),
                MachineOperandView::Shared(&reads[1])
            ),
            order,
        );
    }

    #[test]
    fn different_machine_match_scrutinees_leave_arm_declarations_unread() {
        let _session = crate::kernel::VerificationSession::enter();
        let work = [2u64, 256].map(|arity| {
            let schema =
                KernelMatch::test_scrutinee(vec![
                    AlgebraicValueType::Program(ProgramType::UInt128);
                    arity as usize
                ]);
            let make_match = |variable| {
                KernelMatch::new(
                    KernelType::Program(ProgramType::Int32),
                    KernelTerm::variable(
                        KernelType::Algebraic(schema.algebraic_type.clone()),
                        variable,
                    ),
                    vec![(
                        KernelMatchArm {
                            variant: "Arm".into(),
                            bindings: (0..arity)
                                .map(|index| {
                                    KernelTerm::variable(
                                        KernelType::Program(ProgramType::UInt128),
                                        Variable(1_008_000 + index),
                                    )
                                })
                                .collect(),
                            binding_names: Default::default(),
                        },
                        KernelTerm::int32_literal(1),
                    )],
                )
                .unwrap()
                .into_term()
            };
            let left = make_match(Variable(1_007_990));
            let right = make_match(Variable(1_007_991));
            let operands = [&left, &right].map(MachineOperandView::Shared);
            let (order, work) = crate::instrumentation::measure_deterministic_work(|| {
                machine_operand_syntax_cmp(operands[0], operands[1])
            });
            assert_eq!(order, std::cmp::Ordering::Less);
            assert!(!left.has_cached_machine_leaf() && !right.has_cached_machine_leaf());
            work
        });
        assert_eq!(work[0], work[1]);
    }

    #[test]
    fn machine_match_order_leaves_later_arm_declarations_unread() {
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, AlgebraicTermNode, AlgebraicValue, KernelTermExport,
        };

        let work = [2u64, 256].map(|arity| {
            let _session = crate::kernel::VerificationSession::enter();
            let carrier = MachineIntegerType::Int32;
            let variable = |offset: u64| OldMachineTerm::var(Variable(1_007_410 + offset));
            let arm = |variant: &str, bindings, body| AlgebraicBitvectorMatchArm {
                variant: variant.into(),
                bindings,
                body,
                binding_names: Default::default(),
            };
            let nested = OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                arms: vec![arm("Arm", vec![], variable(0))],
            };
            let mut scrutinee = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32),
                AlgebraicValueType::Program(ProgramType::Int128),
                AlgebraicValueType::Program(ProgramType::UInt128),
            ]);
            scrutinee.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![
                    AlgebraicValue::Program(crate::kernel::int32(nested)),
                    AlgebraicValue::Program(
                        MachineIntegerType::Int128
                            .value_from_term(variable(1))
                            .unwrap(),
                    ),
                    AlgebraicValue::Program(
                        MachineIntegerType::UInt128
                            .value_from_term(variable(2))
                            .unwrap(),
                    ),
                ],
            };
            let native = |bits| OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee.clone()),
                arms: vec![
                    arm(
                        "Arm",
                        vec![
                            AlgebraicValue::Program(crate::kernel::int32(variable(3))),
                            AlgebraicValue::Program(
                                MachineIntegerType::Int128
                                    .value_from_term(variable(4))
                                    .unwrap(),
                            ),
                            AlgebraicValue::Program(
                                MachineIntegerType::UInt128
                                    .value_from_term(variable(5))
                                    .unwrap(),
                            ),
                        ],
                        OldMachineTerm::constant(bits),
                    ),
                    arm(
                        "Later",
                        (0..arity)
                            .map(|index| {
                                AlgebraicValue::Program(
                                    MachineIntegerType::UInt128
                                        .value_from_term(variable(6 + index))
                                        .unwrap(),
                                )
                            })
                            .collect(),
                        variable(6),
                    ),
                ],
            };
            let [a, b] = [native(3), native(4)];
            let expected = a.cmp(&b);
            let mut import = KernelTermImport::for_exact_field_inputs();
            let [a_root, b_root] = [&a, &b].map(|word| import.machine(carrier, word));
            let [a_view, b_view] = [&a_root, &b_root].map(MachineOperandView::Shared);
            let machine_exports = KernelTermExport::machine_export_count();
            let algebraic_exports = KernelTermExport::algebraic_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let (actual, work) = crate::instrumentation::measure_deterministic_work(|| {
                machine_operand_syntax_cmp(a_view, b_view)
            });
            assert_eq!(actual, expected);
            assert_eq!(
                machine_operand_syntax_cmp(a_view, MachineOperandView::Old(&b)),
                expected
            );
            assert_eq!(
                machine_operand_syntax_cmp(MachineOperandView::Old(&a), b_view),
                expected
            );
            assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
            assert_eq!(
                KernelTermExport::algebraic_export_count(),
                algebraic_exports
            );
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
            work
        });
        assert_eq!(work[0], work[1]);
    }
}
