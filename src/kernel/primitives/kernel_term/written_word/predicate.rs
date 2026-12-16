//! Borrow the structural identity of a written predicate operand.
use super::exact_call::{CALL_RANK, ExactCallKey};
use super::exact_key::{
    ExactMixedCallKey, ExactWrittenKey, MIXED_CALL_RANK, READ_RANK, owned_atom_from_root,
};
use super::*;
use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarStorageKey};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

const BINARY_RANK: isize = 2;

#[derive(Clone, Copy)]
pub(in crate::kernel) enum PredicateWord<'a> {
    Native(&'a OldMachineTerm),
    Arithmetic(&'a KernelTerm),
    Match(&'a KernelTerm),
    Fold(&'a KernelTerm),
    Count(&'a SharedPureApplication),
    Root(&'a KernelTerm),
}

impl<'a> PredicateWord<'a> {
    /// The word a predicate operand orders and hashes as: a written word as
    /// itself, a typed root through its retained producer shape.
    pub(in crate::kernel) fn from_operand(operand: MachineOperandView<'a>) -> Self {
        let operand = operand.written_producer();
        match operand {
            MachineOperandView::Old(word) => Self::Native(word),
            MachineOperandView::Shared(root) => {
                Self::from_predicate_view(operand).unwrap_or(Self::Root(root))
            }
        }
    }

    pub(in crate::kernel) fn from_view(view: MachineOperandView<'a>) -> Option<Self> {
        let MachineOperandView::Shared(root) = view else {
            return None;
        };
        matches!(
            root.node(),
            KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
        )
        .then_some(Self::Arithmetic(root))
    }

    pub(in crate::kernel) fn from_predicate_view(view: MachineOperandView<'a>) -> Option<Self> {
        if let MachineOperandView::Shared(root) = view {
            match root.node() {
                KernelTermNode::If { .. } | KernelTermNode::IntegerToMachine { .. } => {
                    return Some(Self::Root(root));
                }
                KernelTermNode::ApplicationCount(count) => {
                    return Some(Self::Count(&count.application));
                }
                KernelTermNode::Fold(_) => return Some(Self::Fold(root)),
                KernelTermNode::Match(_) => return Some(Self::Match(root)),
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                    if root.has_machine_folds() =>
                {
                    return Some(Self::Arithmetic(root));
                }
                node => {
                    if node.exact_written_call_key().is_some()
                        || crate::kernel::machine_integer::comparison::is_promotion_atom(root)
                    {
                        return Some(Self::Root(root));
                    }
                    match node.written_word_slot() {
                        Some(WrittenWordSlot::Compound(compound))
                            if matches!(
                                compound.parts().first(),
                                Some(WrittenCompoundPart::Match(..))
                            ) =>
                        {
                            return Some(Self::Match(root));
                        }
                        _ => {}
                    }
                }
            }
        }
        Self::from_view(view)
    }

    /// A conditional or a havoc match hashes its nested fields in declaration
    /// order. Top-level predicate matches and folds use a storage key instead.
    pub(in crate::kernel) fn hash_structural_operand(
        operand: MachineOperandView<'a>,
        state: &mut impl Hasher,
    ) {
        use std::borrow::Cow;
        enum Field<'a> {
            Word(MachineOperandView<'a>),
            Arm(&'a str, Cow<'a, [AlgebraicValue]>),
            Binders(Variable, Variable),
            CastTypes(MachineIntegerType, MachineIntegerType),
        }

        let mut fields = vec![Field::Word(operand)];
        while let Some(field) = fields.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let operand = match field {
                Field::Arm(variant, bindings) => {
                    variant.hash(state);
                    bindings.hash(state);
                    continue;
                }
                Field::Binders(accumulator, item) => {
                    accumulator.hash(state);
                    item.hash(state);
                    continue;
                }
                Field::CastTypes(source, destination) => {
                    source.hash(state);
                    destination.hash(state);
                    continue;
                }
                Field::Word(view) => view.written_producer(),
            };
            let root = match operand {
                MachineOperandView::Old(word) => {
                    word.hash(state);
                    continue;
                }
                MachineOperandView::Shared(root) => root,
            };
            if let Some(WrittenWordSlot::Compound(word)) = root.node().written_word_slot() {
                fields.push(Field::Word(MachineOperandView::Shared(
                    word.argument_root(),
                )));
                continue;
            }
            if let Some((guard, [yes, no])) = operand.conditional_view() {
                4isize.hash(state);
                guard.stored_field().hash(state);
                fields.extend([Field::Word(no), Field::Word(yes)]);
            } else if let Some((accumulator, item, [start, end, initial, body])) = operand.fold() {
                5isize.hash(state);
                fields.extend([
                    Field::Word(body),
                    Field::Binders(accumulator, item),
                    Field::Word(initial),
                    Field::Word(end),
                    Field::Word(start),
                ]);
            } else if let Some(matched) = operand.matched() {
                8isize.hash(state);
                matched.scrutinee.hash(state);
                matched.arms().len().hash(state);
                for arm in matched.arms().rev() {
                    fields.push(Field::Word(arm.body));
                    fields.push(Field::Arm(
                        arm.variant,
                        arm.written_bindings().expect("machine match bindings"),
                    ));
                }
            } else if let Some((spelling, source, destination, child)) = operand.cast() {
                super::exact_key::CAST_RANK.hash(state);
                spelling.hash(state);
                fields.extend([Field::CastTypes(source, destination), Field::Word(child)]);
            } else if let Some((name, args)) = operand.word_call() {
                CALL_RANK.hash(state);
                name.hash(state);
                args.len().hash(state);
                fields.extend(args.iter().rev().map(Field::Word));
            } else if let Some((name, input)) = root.numeric_conversion_parts() {
                CALL_RANK.hash(state);
                name.hash(state);
                1usize.hash(state);
                fields.push(Field::Word(MachineOperandView::Shared(input)));
            } else if let Some((name, inputs)) = operand.mixed_call() {
                MIXED_CALL_RANK.hash(state);
                name.hash(state);
                inputs.len().hash(state);
                for input in inputs {
                    crate::instrumentation::record_deterministic_work(1);
                    match input {
                        ApplicationArgumentView::Descriptor(argument) => argument.hash(state),
                        ApplicationArgumentView::Scalar(scalar) => {
                            scalar.hash_scalar_argument(state)
                        }
                    }
                }
            } else if let KernelTermNode::FloatCall(call) = root.node() {
                MIXED_CALL_RANK.hash(state);
                call.name.hash(state);
                call.arguments.len().hash(state);
                for (root, carrier) in call.arguments.iter().zip(&call.shared_machine_arguments) {
                    crate::instrumentation::record_deterministic_work(1);
                    if let Some(selected) = carrier {
                        PureFunctionArgument::hash_machine_input(
                            selected.ty(),
                            selected.arithmetic_root(),
                            state,
                        );
                    } else {
                        ExactMixedCallKey::hash_argument_root(root, state);
                    }
                }
            } else if let KernelTermNode::Call { name, arguments } = root.node() {
                MIXED_CALL_RANK.hash(state);
                name.hash(state);
                arguments.len().hash(state);
                for argument in arguments {
                    crate::instrumentation::record_deterministic_work(1);
                    ExactMixedCallKey::hash_argument_root(argument, state);
                }
            } else if let Some(view) = operand.written_argument_operand() {
                fields.push(Field::Word(view));
            } else if let Some(leaf) = operand.written_leaf() {
                ScalarAtom::written(leaf).hash(state);
            } else if let Some(key) = Self::from_operand(operand).exact_written_key() {
                key.hash(state);
            } else if let Some(key) = super::exact_key::float_argument_key(root) {
                key.hash(state);
            } else {
                let word = Self::from_operand(operand);
                match word {
                    Self::Count(_) | Self::Arithmetic(_) => word.hash(state),
                    _ => unreachable!("structural machine operand"),
                }
            }
        }
    }

    fn exact_written_key(self) -> Option<ExactWrittenKey<'a>> {
        match self {
            Self::Native(word) => ExactWrittenKey::from_native(word),
            // A captured application owns the original argument choices. Its
            // visible children can already be normalized observations.
            Self::Root(root)
                if let Some((name, inputs)) = MachineOperandView::Shared(root).mixed_call() =>
            {
                ExactMixedCallKey::for_inputs(name, inputs).map(ExactWrittenKey::MixedCall)
            }
            Self::Root(root) if matches!(root.node(), KernelTermNode::WrittenMachine(_)) => root
                .node()
                .exact_written_call_key()
                .or_else(|| ExactWrittenKey::from_slot(root.node().written_word_slot()?)),
            // An owned read in either form keys by its selected read.
            Self::Root(root)
                if let KernelTermNode::MachineWordCall { name, arguments } = root.node() =>
            {
                Some(ExactWrittenKey::Call(std::borrow::Cow::Owned(
                    ExactCallKey::from_roots(name, arguments)?,
                )))
            }
            Self::Root(root) if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) => {
                owned_atom_from_root(root).or_else(|| Self::exported_read_key(root))
            }
            // A retained cast records the original encoding and formats,
            // even when its input could be converted to a constant. Read
            // the terminal producer without normalizing the cast.
            Self::Root(root)
                if matches!(
                    root.node(),
                    KernelTermNode::MachineLiteral(_)
                        | KernelTermNode::Variable(_)
                        | KernelTermNode::ThreadHandle(_)
                        | KernelTermNode::IntegerToMachine { .. }
                ) || matches!(Self::direct_call(root), Some((MIXED_CALL_RANK, _)))
                    || Self::has_keyed_cast_source(root) =>
            {
                owned_atom_from_root(root)
            }
            _ => None,
        }
        .or_else(|| {
            // Use the same head fields for a slot, an observed occurrence and
            // a direct producer. In particular a pointer's access class is
            // evidence, not a component of its written address key.
            let operand = match self {
                Self::Root(root) => MachineOperandView::Shared(root),
                Self::Native(word) => MachineOperandView::Old(word),
                _ => return None,
            };
            if let Some((destination, guard)) = operand.boolean_conversion() {
                return Some(ExactWrittenKey::BooleanCast(destination, guard));
            }
            if let Some((destination, value)) = operand.stored_integer_conversion() {
                return Some(ExactWrittenKey::IntegerConversion(value, destination));
            }
            Some(ExactWrittenKey::ProjectedAddress(
                operand.written_integer_address()?.clone(),
            ))
        })
    }

    /// The read a typed read root's written word names: the registered read
    /// of its descriptor at its load kind, whatever integer type the root
    /// reads it at. A `uint32` read of an `int32` cell writes the `int32`
    /// read, so it keys as that read without exporting. A descriptor whose
    /// load was never registered as a read site has no key here.
    fn exported_read_key(root: &KernelTerm) -> Option<ExactWrittenKey<'a>> {
        let KernelTermNode::MemoryLoad {
            point,
            address,
            kind,
            ..
        } = root.node()
        else {
            return None;
        };
        let read = crate::kernel::WrittenMachineRead::from_descriptor(point, address, *kind)?;
        if !read.is_read_site() {
            return None;
        }
        let (load, kind) = read.borrowed_identity();
        Some(ExactWrittenKey::Read(load.clone(), kind))
    }

    // A captured application keeps the caller's original argument slots.
    // Only a direct machine call takes its written arguments from the node.
    fn direct_call(root: &KernelTerm) -> Option<(isize, &str)> {
        match root.node() {
            KernelTermNode::MachineWordCall { name, .. } => Some((CALL_RANK, name)),
            KernelTermNode::Call { name, .. } if root.captured_machine_application().is_none() => {
                let KernelType::Program(ty) = root.ty() else {
                    return None;
                };
                MachineIntegerType::from_program_type(*ty)?;
                Some((MIXED_CALL_RANK, name))
            }
            _ => None,
        }
    }

    fn has_keyed_cast_source(root: &KernelTerm) -> bool {
        let KernelTermNode::MachineCast { operand, .. } = root.node() else {
            return false;
        };
        let mut operand = operand;
        while let KernelTermNode::MachineCast { operand: child, .. } = operand.node() {
            operand = child;
        }
        matches!(
            operand.node(),
            KernelTermNode::MachineLiteral(_)
                | KernelTermNode::Variable(_)
                | KernelTermNode::ThreadHandle(_)
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::IntegerToMachine { .. }
                | KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::MachineBinary { .. }
                | KernelTermNode::MachineUnary { .. }
        ) || matches!(Self::direct_call(operand), Some((MIXED_CALL_RANK, _)))
    }

    /// The rank the derived order of this word's written form reads first.
    fn variant_rank(self) -> Option<isize> {
        Some(match self {
            Self::Native(word) => word.variant_rank(),
            Self::Arithmetic(root) => match root.node() {
                KernelTermNode::MachineBinary { .. } => BINARY_RANK,
                _ => 3,
            },
            Self::Fold(_) => 5,
            Self::Match(_) => 8,
            Self::Count(_) => 19,
            Self::Root(root) if matches!(root.node(), KernelTermNode::If { .. }) => 4,
            Self::Root(root) if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) => {
                READ_RANK
            }
            Self::Root(root) if let Some((rank, _)) = Self::direct_call(root) => rank,
            Self::Root(_) => self.exact_written_key()?.rank(),
        })
    }

    // Compare ranks and call names before visiting a potentially large argument DAG.
    fn compare_root(root: &'a KernelTerm, other: Self) -> Option<Ordering> {
        let right_call = match other {
            Self::Root(right) => Self::direct_call(right),
            _ => None,
        };
        let left = Self::Root(root);
        match (Self::direct_call(root), right_call) {
            (Some(a), Some(b)) if a != b => return Some(a.cmp(&b)),
            (Some(_), None) | (None, Some(_)) => {
                let order = left.variant_rank()?.cmp(&other.variant_rank()?);
                if !order.is_eq() {
                    return Some(order);
                }
            }
            _ => {}
        }
        if let Some(a) = left.exact_written_key()
            && let Some(b) = other.exact_written_key()
        {
            return Some(a.cmp(&b));
        }
        let rank = left.variant_rank()?;
        let other = other.variant_rank()?;
        (rank != other).then(|| rank.cmp(&other))
    }

    fn order_root(root: &'a KernelTerm, other: Self) -> Ordering {
        if let Some(order) = Self::compare_root(root, other) {
            return order;
        }
        let operand = MachineOperandView::Shared(root).written_producer();
        if let Self::Count(count) = other {
            return operand.counted_application().cmp(&Some(count));
        }
        // Compare the constructor fields that have no independent atom key.
        // In particular a choice compares its guard before either branch.
        crate::kernel::machine_operand_syntax_cmp(operand, other.operator_view())
    }

    fn operator_view(self) -> MachineOperandView<'a> {
        match self {
            Self::Native(word) => MachineOperandView::Old(word),
            Self::Arithmetic(root) | Self::Fold(root) | Self::Match(root) | Self::Root(root) => {
                MachineOperandView::Shared(root)
            }
            Self::Count(_) => unreachable!("count has its own comparison"),
        }
    }

    /// Discriminants settle unlike operators without visiting their operands.
    /// For equal binary operators compare children in written order, so the
    /// first difference can leave the rest of a shared expression untouched.
    fn compare_operators(self, other: Self) -> Ordering {
        let rank = self.variant_rank().expect("operator rank");
        let order = rank.cmp(&other.variant_rank().expect("operator rank"));
        if !order.is_eq() {
            return order;
        }
        let (left, right) = (self.operator_view(), other.operator_view());
        if matches!((left, right), (MachineOperandView::Shared(a), MachineOperandView::Shared(b)) if a == b)
        {
            return Ordering::Equal;
        }
        if rank == BINARY_RANK {
            let (af, ao, [al, ar]) = left.binary_roots().expect("binary rank");
            let (bf, bo, [bl, br]) = right.binary_roots().expect("binary rank");
            return (ao, af)
                .cmp(&(bo, bf))
                .then_with(|| StoredBinaryOperand::compare_roots(al, bl))
                .then_with(|| StoredBinaryOperand::compare_roots(ar, br));
        }
        left.written_scalar_key().cmp(&right.written_scalar_key())
    }
}

impl PredicateWord<'_> {
    /// Identity for memory resolution requires a comparison that can be
    /// decided from the two selected inputs.
    pub(in crate::kernel) fn same_without_export(self, other: Self) -> bool {
        match (self, other) {
            (Self::Root(left), Self::Root(right)) if left == right => true,
            (Self::Root(root), word) | (word, Self::Root(root)) => {
                Self::compare_root(root, word).is_some_and(Ordering::is_eq)
            }
            _ => self == other,
        }
    }
}

impl Ord for PredicateWord<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (*self, *other) {
            (Self::Native(a), Self::Native(b)) => a.cmp(b),
            (Self::Root(left), Self::Root(right)) if left == right => Ordering::Equal,
            (Self::Root(root), right) => Self::order_root(root, right),
            (left, Self::Root(root)) => Self::order_root(root, left).reverse(),
            (Self::Count(a), Self::Count(b))
            | (Self::Count(a), Self::Native(OldMachineTerm::PureApplicationCount(b))) => a.cmp(b),
            (Self::Native(OldMachineTerm::PureApplicationCount(a)), Self::Count(b)) => a.cmp(b),
            (Self::Count(_), _) => Ordering::Greater,
            (_, Self::Count(_)) => Ordering::Less,
            (left, right) => left.compare_operators(right),
        }
    }
}
impl PartialOrd for PredicateWord<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Eq for PredicateWord<'_> {}
impl PartialEq for PredicateWord<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Hash for PredicateWord<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match *self {
            Self::Count(application) => {
                19isize.hash(state);
                application.hash(state);
            }
            Self::Fold(root) => {
                5isize.hash(state);
                root.scalar_storage_key().hash(state);
            }
            Self::Native(word @ OldMachineTerm::RangeFold { .. }) => {
                5isize.hash(state);
                ScalarStorageKey::native(word).hash(state);
            }
            Self::Match(root) => {
                8isize.hash(state);
                root.scalar_storage_key().hash(state);
            }
            Self::Native(word @ OldMachineTerm::AlgebraicMatch { .. }) => {
                8isize.hash(state);
                ScalarStorageKey::native(word).hash(state);
            }
            Self::Native(word) => word.hash(state),
            Self::Root(root) => {
                let operand = MachineOperandView::Shared(root);
                if let Some(key) = self.exact_written_key() {
                    key.hash(state);
                } else if let Some(leaf) = operand.written_leaf() {
                    ScalarAtom::written(leaf).hash(state);
                } else if !root.hash_leaf_binary_as_word(state) {
                    Self::hash_structural_operand(operand, state);
                }
            }
            Self::Arithmetic(root) => match root.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => {
                    BINARY_RANK.hash(state);
                    operator.hash(state);
                    format.hash(state);
                    for child in arguments {
                        if let Some(leaf) = MachineOperandView::Shared(child).written_leaf() {
                            ScalarAtom::written(leaf).hash(state);
                        } else {
                            ScalarStorageKey::written_arithmetic_child(child)
                                .hash_word_operand(state);
                        }
                    }
                }
                KernelTermNode::MachineUnary { .. } => {
                    3isize.hash(state);
                    root.scalar_storage_key().hash(state);
                }
                _ => unreachable!("written arithmetic"),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn choices_order_guard_then_both_branches_without_opening_words() {
        use crate::kernel::test_terms::{int32_literal, machine_if};
        let _session = crate::kernel::VerificationSession::enter();
        let guards = [719_095, 719_096].map(|id| StoredConditionTerm::variable(Variable(id)));
        let make = |index: usize, yes, no| {
            machine_if(&guards[index], int32_literal(yes), int32_literal(no))
        };
        let exports = KernelTermExport::machine_export_count();
        let roots = [make(0, 1, 2), make(0, 1, 3), make(0, 2, 0), make(1, 0, 0)];
        for (i, a) in roots.iter().enumerate() {
            for (j, b) in roots.iter().enumerate() {
                let left = PredicateWord::from_operand(MachineOperandView::Shared(a));
                let right = PredicateWord::from_operand(MachineOperandView::Shared(b));
                let expected = guards[usize::from(i == 3)]
                    .cmp(&guards[usize::from(j == 3)])
                    .then(i.cmp(&j));
                assert_eq!(left.cmp(&right), expected);
            }
            assert!(!a.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn predicate_keys_keep_address_and_conversion_fields_without_export() {
        use crate::kernel::{
            Address, AddressObjectClass, IntegerTerm, SharedIntegerTerm, WrittenWordSlot as Slot,
        };
        use std::hash::DefaultHasher;
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let address = Address::symbolic(Variable(1_048_201));
        let flag = StoredConditionTerm::variable(Variable(1_048_202));
        let integer: SharedIntegerTerm = IntegerTerm::constant_i64(47).into();
        let direct = [
            KernelTerm::numeric_address_term(format, &address, AddressObjectClass::NONE),
            KernelTerm::integer_to_machine(format, integer.root().clone()).unwrap(),
            KernelTerm::bool_cast(format, flag.kernel_operand()).unwrap(),
        ];
        let slots = [
            Slot::Address(
                Box::new(address.clone()),
                AddressObjectClass::NONE,
                Default::default(),
            ),
            Slot::IntegerConversion(integer.clone(), format, Default::default()),
            Slot::BoolCast(format, flag.clone(), Default::default()),
        ]
        .map(|slot| KernelTerm::from_written_word_slot(format, slot));
        let keys = [
            ExactWrittenKey::ProjectedAddress(address),
            ExactWrittenKey::IntegerConversion(integer, format),
            ExactWrittenKey::BooleanCast(format, flag),
        ];
        let hash = |word: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            word.hash(&mut state);
            state.finish()
        };
        let before = crate::omt_census::conversion_count();
        for (i, root) in direct.iter().enumerate() {
            let word = PredicateWord::from_operand(MachineOperandView::Shared(root));
            for (j, slot) in slots.iter().enumerate() {
                let other = PredicateWord::from_operand(MachineOperandView::Shared(slot));
                assert_eq!(word.cmp(&other), keys[i].cmp(&keys[j]));
                assert_eq!(word.same_without_export(other), i == j);
                if i == j {
                    let mut state = DefaultHasher::new();
                    keys[i].hash(&mut state);
                    assert_eq!(hash(word), state.finish());
                    assert_eq!(hash(other), state.finish());
                }
            }
            assert!(!root.has_exported_machine_leaf());
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
    }

    #[test]
    fn predicate_casts_preserve_literal_and_operator_spelling_without_folding() {
        use crate::kernel::{MachineCastSpelling, test_terms as t};
        use MachineIntegerType::{Int32, UInt32, UInt64};
        use std::hash::DefaultHasher;
        let _session = crate::kernel::VerificationSession::enter();
        let x = t::int32_variable(1_048_208);
        let literal = t::int32_literal(19);
        let negative =
            KernelTerm::machine_unary_shared(Int32, MachineUnaryOp::BitwiseNot, x.clone());
        let sum = t::int32_add(x, literal.clone());
        let roots = [literal, negative, sum].map(|child| {
            let cast =
                KernelTerm::machine_cast_shared(MachineCastSpelling::Generic, Int32, UInt32, child);
            KernelTerm::machine_cast_shared(MachineCastSpelling::UInt64From32, UInt32, UInt64, cast)
        });
        let originals = roots
            .each_ref()
            .map(|root| owned_atom_from_root(root).expect("exact nested cast"));
        let words = roots
            .each_ref()
            .map(|root| PredicateWord::from_operand(MachineOperandView::Shared(root)));
        let hash = |word: PredicateWord<'_>| {
            let mut hasher = DefaultHasher::new();
            word.hash(&mut hasher);
            hasher.finish()
        };
        let before = crate::omt_census::conversion_count();
        for (i, word) in words.iter().enumerate() {
            let mut expected = DefaultHasher::new();
            originals[i].hash(&mut expected);
            assert_eq!(hash(*word), expected.finish());
            assert_eq!(word.variant_rank(), Some(12));
            assert_eq!(word.exact_written_key().unwrap(), originals[i]);
            for (j, other) in words.iter().enumerate() {
                assert_eq!(word.cmp(other), originals[i].cmp(&originals[j]));
                assert_eq!(word.same_without_export(*other), i == j);
            }
            assert!(!roots[i].has_exported_machine_leaf());
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
    }

    fn assert_arithmetic_fields<const N: usize>(roots: [KernelTerm; N]) {
        use std::hash::DefaultHasher;
        let before = crate::omt_census::conversion_count();
        let keys = roots.each_ref().map(KernelTerm::scalar_storage_key);
        let words = roots.each_ref().map(|root| {
            PredicateWord::from_view(MachineOperandView::Shared(root)).expect("retained arithmetic")
        });
        for (i, key) in keys.iter().enumerate() {
            let PredicateWord::Arithmetic(compound) = words[i] else {
                unreachable!()
            };
            let mut expected = DefaultHasher::new();
            let mut actual = DefaultHasher::new();
            key.hash_stored_word(&mut expected);
            words[i].hash(&mut actual);
            assert_eq!(actual.finish(), expected.finish(), "hash {i}");
            for (j, other) in keys.iter().enumerate() {
                assert_eq!(words[i].cmp(&words[j]), key.cmp(other), "{i} against {j}");
                assert_eq!(words[i].same_without_export(words[j]), i == j);
            }
            assert!(!compound.has_cached_native_argument());
            assert!(!compound.has_exported_machine_leaf());
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
    }

    #[test]
    fn retained_predicate_arithmetic_matches_written_order_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms as roots;
        use MachineBinaryOp::{Add, Multiply, Subtract};
        use MachineIntegerType::{Int32, UInt32};

        let binary = |op, format, left, right| roots::binary(format, op, left, right);
        let nested = || {
            binary(
                Multiply,
                Int32,
                roots::int32_var(Variable(99171)),
                roots::int32_literal(3),
            )
        };
        let roots = [
            binary(Add, Int32, nested(), roots::int32_literal(1)),
            binary(Add, UInt32, nested(), roots::int32_literal(1)),
            binary(Add, Int32, nested(), roots::int32_literal(2)),
            binary(Subtract, Int32, nested(), roots::int32_literal(1)),
            binary(
                Add,
                Int32,
                KernelTerm::machine_unary_shared(Int32, MachineUnaryOp::BitwiseNot, nested()),
                roots::int32_literal(1),
            ),
        ];
        assert_arithmetic_fields(roots);
    }

    /// Exercise order and hash across nested operators, casts and complements.
    #[test]
    fn retained_arithmetic_over_compound_children_matches_written_order_and_hash() {
        use crate::kernel::test_terms as roots;
        use MachineBinaryOp::{Add, Multiply};
        use MachineIntegerType::{Int32, Int64};
        use MachineUnaryOp::BitwiseNot;

        let _session = crate::kernel::VerificationSession::enter();
        let binary = |op, left, right| roots::binary(Int32, op, left, right);
        let x = || roots::int32_variable(99_272);
        let y = || roots::int32_variable(99_273);
        let narrow = |value| roots::machine_cast(Int64, Int32, value);
        let wide = || roots::int64_var(Variable(99_274));
        let roots = [
            binary(Add, x(), roots::int32_literal(1)),
            binary(Add, narrow(wide()), roots::int32_literal(1)),
            binary(Add, narrow(wide()), x()),
            binary(Add, roots::int32_literal(1), narrow(wide())),
            binary(Multiply, narrow(wide()), narrow(wide())),
            binary(Add, binary(Multiply, x(), y()), narrow(wide())),
            binary(Add, binary(Multiply, y(), x()), narrow(wide())),
            binary(Add, binary(Multiply, x(), y()), binary(Add, x(), y())),
            KernelTerm::machine_unary_shared(Int32, BitwiseNot, binary(Add, x(), y())),
            KernelTerm::machine_unary_shared(Int32, BitwiseNot, narrow(wide())),
            binary(
                Add,
                KernelTerm::machine_unary_shared(Int32, BitwiseNot, binary(Add, x(), y())),
                roots::int32_literal(2),
            ),
        ];
        assert_arithmetic_fields(roots);
    }
}

#[cfg(test)]
mod keyed_rank_tests {
    use super::*;
    use std::hash::DefaultHasher;

    /// A call root, keyed exactly, orders against an operator word of
    /// another variant by rank without exporting either, and every pair
    /// orders and hashes as the written words do.
    #[test]
    fn captured_mixed_call_predicates_compare_selected_slots_without_opening_outputs() {
        use crate::kernel::test_terms as roots;
        use MachineIntegerType::Int32;
        let _session = crate::kernel::VerificationSession::enter();
        let name = "captured_predicate";
        let captured_argument = |n| {
            PureFunctionArgument::SharedMachine(
                SharedMachineIntegerTerm::from_shared(Int32, roots::int32_literal(n)).unwrap(),
            )
        };
        let application = SharedPureApplication::intern_fixture(
            name.into(),
            vec![captured_argument(7), captured_argument(9)],
        );
        let captured = KernelTermImport::for_exact_field_inputs().machine_call(Int32, &application);
        assert!(captured.captured_machine_application().is_some());
        let written = |values: [u32; 2]| {
            roots::written_mixed_call(
                Int32,
                name,
                values
                    .into_iter()
                    .map(|n| PureFunctionArgument::Value(roots::int32_literal_value(n)))
                    .collect(),
                DeclaredResultType::int32(),
            )
        };
        let same = written([7, 9]);
        let reversed = written([9, 7]);
        let before = KernelTermExport::machine_export_count();
        let [a, b, c] = [&captured, &same, &reversed]
            .map(|root| PredicateWord::from_operand(MachineOperandView::Shared(root)));
        assert!(a.same_without_export(b));
        assert!(!a.same_without_export(c));
        assert!(a == b);
        let order = a.cmp(&c);
        assert_ne!(order, Ordering::Equal);
        assert_eq!(b.cmp(&c), order);
        let hash = |word: PredicateWord<'_>| {
            let mut state = DefaultHasher::new();
            word.hash(&mut state);
            state.finish()
        };
        let fingerprint = hash(a);
        assert_eq!(fingerprint, hash(b));
        assert!(!application.has_native_call_output());
        assert_eq!(
            captured
                .captured_machine_application()
                .unwrap()
                .payload_id(),
            application.payload_id()
        );
        assert!(!captured.has_exported_machine_leaf());
        for root in [&same, &reversed] {
            let call = root.node().written_word_mixed_call().unwrap();
            assert!(!call.has_native_output());
            assert!(call.parts().1.iter().all(|slot| matches!(slot,
                ApplicationSlot::Scalar {output, ..} if output.get().is_none()
            )));
        }
        assert_eq!(KernelTermExport::machine_export_count(), before);
        let key = |[a, b]: [u32; 2]| {
            ExactWrittenKey::mixed_call(name, &[captured_argument(a), captured_argument(b)])
                .unwrap()
        };
        let expected = key([7, 9]);
        let mut state = DefaultHasher::new();
        expected.hash(&mut state);
        assert_eq!(fingerprint, state.finish());
        assert_eq!(order, expected.cmp(&key([9, 7])));
        assert!(!application.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    // Compare each predicate with the fields of its declared input class.
    // The ranks are fixed independently of the predicate implementation.
    fn assert_call_fields<const N: usize>(
        roots: &[KernelTerm; N],
        inputs: &[PredicateWord<'_>; N],
        ranks: [isize; N],
    ) {
        let before = crate::omt_census::conversion_count();
        let keys = roots.each_ref().map(|root| match root.node() {
            KernelTermNode::MachineUnary { .. } | KernelTermNode::MachineBinary { .. } => None,
            KernelTermNode::MachineWordCall { name, arguments } => Some(ExactWrittenKey::Call(
                std::borrow::Cow::Owned(ExactCallKey::from_roots(name, arguments).unwrap()),
            )),
            _ => Some(owned_atom_from_root(root).expect("exact input")),
        });
        for (i, input) in inputs.iter().enumerate() {
            let mut actual = DefaultHasher::new();
            let mut expected = DefaultHasher::new();
            input.hash(&mut actual);
            assert_eq!(input.variant_rank(), Some(ranks[i]));
            match &keys[i] {
                Some(key) => key.hash(&mut expected),
                None => roots[i]
                    .scalar_storage_key()
                    .hash_stored_word(&mut expected),
            }
            assert_eq!(actual.finish(), expected.finish(), "hash {i}");
            for (j, other) in inputs.iter().enumerate() {
                let order = ranks[i]
                    .cmp(&ranks[j])
                    .then_with(|| match (&keys[i], &keys[j]) {
                        (Some(a), Some(b)) => a.cmp(b),
                        (None, None) => roots[i]
                            .scalar_storage_key()
                            .cmp(&roots[j].scalar_storage_key()),
                        _ => unreachable!("distinct input ranks"),
                    });
                assert_eq!(input.cmp(other), order, "{i} against {j}");
                assert_eq!(input.same_without_export(*other), order.is_eq());
            }
            assert!(!roots[i].has_exported_machine_leaf());
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
    }

    #[test]
    fn direct_call_predicates_keep_written_argument_order_and_hash_without_export() {
        use crate::kernel::test_terms as roots;
        use MachineIntegerType::{Int32, Int64};
        let _session = crate::kernel::VerificationSession::enter();
        let var = roots::int32_variable(99_378);
        let literal = roots::int32_literal(9);
        let call = |name: &str, arguments| {
            KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32),
                name.into(),
                arguments,
            )
        };
        let f = call("predicate_f", vec![var.clone(), literal.clone()]);
        let g = call("predicate_g", vec![var.clone()]);
        let word = roots::word_call(Int32, "predicate_f", vec![var.clone()]);
        let nested = roots::word_call(Int32, "predicate_f", vec![word.clone(), literal.clone()]);
        let roots = [
            f.clone(),
            call("predicate_f", vec![literal.clone(), var.clone()]),
            call("predicate_f", vec![var.clone()]),
            g.clone(),
            roots::machine_cast(Int32, Int64, f),
            roots::machine_cast(Int32, Int64, g),
            roots::binary(Int32, MachineBinaryOp::Add, var.clone(), literal),
            var,
            word,
            nested,
        ];
        let inputs = roots
            .each_ref()
            .map(|root| PredicateWord::from_operand(MachineOperandView::Shared(root)));
        let before = KernelTermExport::machine_export_count();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let cell = crate::kernel::Address::symbolic(Variable(99_379));
        let read = KernelTerm::scalar_read_descriptor(
            Int32,
            &state.program_point(),
            &cell,
            crate::kernel::LoadKind::Int32,
        )
        .expect("typed read");
        let read_key = PredicateWord::from_operand(MachineOperandView::Shared(&read));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(inputs[0] < inputs[3]);
            assert!(inputs[3] > inputs[6]);
            assert!(inputs[2] > inputs[8]);
            assert!(inputs[9] < read_key);
            assert!(read_key > inputs[9]);
        });
        assert!(!read.has_cached_machine_leaf());
        assert_eq!(work, 0);
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(roots.iter().all(|root| !root.has_machine_leaf_output()));
        assert_call_fields(&roots, &inputs, [7, 7, 7, 7, 12, 12, 2, 1, 6, 6]);
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn a_keyed_call_orders_against_operator_words_by_rank_without_export() {
        use crate::kernel::test_terms as roots;
        use MachineBinaryOp::Add;
        use MachineIntegerType::{Int32, Int64};
        let _session = crate::kernel::VerificationSession::enter();
        let x = || roots::int32_variable(99_381);
        let narrow = || roots::machine_cast(Int64, Int32, roots::int64_var(Variable(99_382)));
        let call = |name: &str, arguments: Vec<KernelTerm>| {
            KernelTerm::written_word_call(
                Int32,
                name.into(),
                arguments
                    .into_iter()
                    .map(|root| WrittenWordSlot::rewritten_argument(root).unwrap()),
            )
        };
        let binary = |left, right| roots::binary(Int32, Add, left, right);
        let roots = [
            call("keyed_rank_f", vec![x()]),
            call("keyed_rank_g", vec![x(), roots::int32_literal(1)]),
            binary(narrow(), x()),
            binary(binary(x(), x()), narrow()),
            KernelTerm::machine_unary_shared(
                Int32,
                MachineUnaryOp::BitwiseNot,
                binary(narrow(), x()),
            ),
        ];
        let words = roots.each_ref().map(|root| {
            PredicateWord::from_predicate_view(MachineOperandView::Shared(root)).expect("word")
        });
        assert!(matches!(words[0], PredicateWord::Root(_)));
        assert!(matches!(words[1], PredicateWord::Root(_)));
        let before = crate::omt_census::conversion_count();
        for call in &words[..2] {
            for operator in &words[2..] {
                let _ = call.cmp(operator);
                let _ = operator.cmp(call);
            }
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
        assert!(
            roots[..2]
                .iter()
                .all(|root| !root.node().written_call_has_native_output())
        );
        assert_call_fields(&roots, &words, [6, 6, 2, 2, 3]);
        assert!(
            roots[..2]
                .iter()
                .all(|root| !root.node().written_call_has_native_output())
        );
    }
}

#[cfg(test)]
mod reinterpreted_read_tests {
    use super::*;
    use crate::kernel::{Address, LoadKind, VerificationSession};
    use std::hash::DefaultHasher;

    /// A uint32 view of an int32 cell keeps the selected load and its Int32 kind.
    #[test]
    fn a_reinterpreted_read_keys_as_the_read_it_writes() {
        use MachineIntegerType::UInt32;
        let _session = VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let cells = [99_481, 99_482].map(|cell| Address::symbolic(Variable(cell)));
        let loads = cells
            .each_ref()
            .map(|cell| Load::at(point.clone().for_exact_read(), cell));
        let signed = cells.each_ref().map(|cell| {
            KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                &point.clone().for_exact_read(),
                cell,
                LoadKind::Int32,
            )
            .unwrap()
        });
        let views = cells.each_ref().map(|cell| {
            KernelTerm::scalar_read_descriptor(
                UInt32,
                &point.clone().for_exact_read(),
                cell,
                LoadKind::Int32,
            )
            .expect("uint32 read of an int32 cell")
        });
        assert!(
            views
                .iter()
                .all(|view| matches!(view.node(), KernelTermNode::MemoryLoad { .. }))
        );
        assert!(views.iter().all(|view| view.owned_integer_read().is_none()));
        let others = [
            crate::kernel::test_terms::int32_variable(99_483),
            crate::kernel::test_terms::int32_literal(5),
        ];
        let before = crate::omt_census::conversion_count();
        for (i, view) in views.iter().enumerate() {
            let word = PredicateWord::from_operand(MachineOperandView::Shared(view));
            assert!(matches!(word, PredicateWord::Root(_)));
            let mut actual = DefaultHasher::new();
            word.hash(&mut actual);
            let mut expected = DefaultHasher::new();
            9isize.hash(&mut expected);
            loads[i].hash(&mut expected);
            LoadKind::Int32.hash(&mut expected);
            assert_eq!(actual.finish(), expected.finish());
            for (j, load) in loads.iter().enumerate() {
                for root in [&views[j], &signed[j]] {
                    let other = PredicateWord::from_operand(MachineOperandView::Shared(root));
                    assert_eq!(word.cmp(&other), loads[i].cmp(load));
                    assert_eq!(other.cmp(&word), load.cmp(&loads[i]));
                }
            }
            for root in &others {
                let other = PredicateWord::from_operand(MachineOperandView::Shared(root));
                assert_eq!(word.cmp(&other), Ordering::Greater);
                assert_eq!(other.cmp(&word), Ordering::Less);
            }
            assert!(view.owned_integer_read().is_none());
        }
        assert_eq!(crate::omt_census::conversion_count(), before);
    }
}

#[cfg(test)]
mod promotion_identity_tests {
    use super::*;
    use crate::kernel::{KernelTermExport, MachineCastSpelling, VerificationSession};
    use std::hash::DefaultHasher;

    /// Cast spelling precedes the operand. The format pairs follow it
    /// from the innermost cast outwards.
    #[test]
    fn a_typed_promotion_orders_and_hashes_as_its_written_cast() {
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let variable =
            |ty: Ty, id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id));
        let cast = |encoding, source, destination, operand| {
            KernelTerm::machine_cast_shared(encoding, source, destination, operand)
        };
        let generic = MachineCastSpelling::Generic;
        let roots = [
            cast(
                generic,
                Ty::Int32,
                Ty::UInt32,
                variable(Ty::Int32, 1_041_000),
            ),
            cast(
                generic,
                Ty::UInt32,
                Ty::Int32,
                variable(Ty::UInt32, 1_041_000),
            ),
            cast(
                generic,
                Ty::UInt32,
                Ty::Int32,
                variable(Ty::UInt32, 1_041_001),
            ),
            cast(generic, Ty::Int8, Ty::Int32, variable(Ty::Int8, 1_041_002)),
            cast(
                generic,
                Ty::UInt16,
                Ty::UInt32,
                variable(Ty::UInt16, 1_041_002),
            ),
            cast(
                generic,
                Ty::UInt16,
                Ty::Int32,
                variable(Ty::UInt16, 1_041_003),
            ),
            cast(
                generic,
                Ty::UInt32,
                Ty::Int32,
                cast(
                    MachineCastSpelling::UInt32From64,
                    Ty::UInt64,
                    Ty::UInt32,
                    variable(Ty::UInt64, 1_041_004),
                ),
            ),
        ];
        assert!(
            roots
                .iter()
                .all(crate::kernel::machine_integer::comparison::is_promotion_atom)
        );
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable};
        let others = [
            int32_variable(1_041_000),
            int32_variable(1_041_005),
            int32_literal(7),
            int32_add(int32_variable(1_041_000), int32_literal(1)),
        ];
        let formats = [
            (Ty::Int32, Ty::UInt32),
            (Ty::UInt32, Ty::Int32),
            (Ty::UInt32, Ty::Int32),
            (Ty::Int8, Ty::Int32),
            (Ty::UInt16, Ty::UInt32),
            (Ty::UInt16, Ty::Int32),
            (Ty::UInt32, Ty::Int32),
        ];
        let variables = [0, 0, 1, 2, 2, 3, 4];
        let exports = KernelTermExport::machine_export_count();
        let words = roots.each_ref().map(|root| {
            PredicateWord::from_predicate_view(MachineOperandView::Shared(root))
                .expect("a promotion identity")
        });
        for (i, word) in words.iter().enumerate() {
            assert!(matches!(word, PredicateWord::Root(_)));
            let mut actual = DefaultHasher::new();
            word.hash(&mut actual);
            let mut expected = DefaultHasher::new();
            12isize.hash(&mut expected);
            generic.hash(&mut expected);
            if i == 6 {
                12isize.hash(&mut expected);
                MachineCastSpelling::UInt32From64.hash(&mut expected);
            }
            1isize.hash(&mut expected);
            Variable(1_041_000 + variables[i]).hash(&mut expected);
            if i == 6 {
                (Ty::UInt64, Ty::UInt32).hash(&mut expected);
            }
            formats[i].hash(&mut expected);
            assert_eq!(actual.finish(), expected.finish(), "promotion {i}");
            for (j, other) in words.iter().enumerate() {
                assert_eq!(word.cmp(other), i.cmp(&j), "promotion {i} against {j}");
            }
            for root in &others {
                let other = PredicateWord::from_operand(MachineOperandView::Shared(root));
                assert_eq!(word.cmp(&other), Ordering::Greater);
                assert_eq!(other.cmp(word), Ordering::Less);
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn variant_rank_is_the_first_hash_field_and_primary_order() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable, machine_if};
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let variable = int32_variable(1_041_010);
        let roots = [
            int32_literal(3),
            variable.clone(),
            int32_add(variable.clone(), int32_literal(1)),
            KernelTerm::machine_unary_shared(
                Ty::Int32,
                MachineUnaryOp::BitwiseNot,
                variable.clone(),
            ),
            machine_if(
                &StoredConditionTerm::variable(Variable(1_041_011)),
                variable.clone(),
                int32_literal(1),
            ),
            KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                Ty::Int32,
                Ty::UInt32,
                variable,
            ),
            KernelTerm::thread_handle(ThreadHandleId(1_041_012)),
        ];
        let samples = roots
            .each_ref()
            .map(|root| PredicateWord::from_operand(MachineOperandView::Shared(root)));
        let ranks = [0isize, 1, 2, 3, 4, 12, 18];
        #[derive(Default)]
        struct FirstWrite(Option<Vec<u8>>);
        impl Hasher for FirstWrite {
            fn write(&mut self, bytes: &[u8]) {
                self.0.get_or_insert_with(|| bytes.to_vec());
            }
            fn finish(&self) -> u64 {
                0
            }
        }
        for (i, word) in samples.iter().enumerate() {
            assert_eq!(word.variant_rank(), Some(ranks[i]));
            let mut first = FirstWrite::default();
            word.hash(&mut first);
            assert_eq!(first.0, Some(ranks[i].to_ne_bytes().to_vec()));
            for (j, other) in samples.iter().enumerate() {
                assert_eq!(word.cmp(other), ranks[i].cmp(&ranks[j]));
            }
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/kernel/primitives/kernel_term/written_word/predicate.rs");
}
