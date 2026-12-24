//! Readers and reconstruction for retained offset conditions. These preserve
//! native offset policy; the bounded residue test keeps its existing limits.
use super::*;

impl KernelAddressOffset {
    pub(super) fn constant_value(&self) -> Option<i64> {
        match self {
            Self::Constant(value) => Some(*value),
            Self::Variable(_) => None,
            Self::Add([a, b]) => a.as_const()?.checked_add(b.as_const()?),
            Self::Int32Scaled { value, byte_width } => {
                (MachineOperandView::Shared(value).word32_constant()? as i32 as i64)
                    .checked_mul(*byte_width)
            }
            Self::Int64Scaled {
                value,
                byte_width,
                unsigned,
            } => {
                let value = MachineOperandView::Shared(value);
                let value = if *unsigned {
                    i64::try_from(value.uint64_constant()?).ok()?
                } else {
                    value.int64_constant()?
                };
                value.checked_mul(*byte_width)
            }
        }
    }
}

impl SharedAddressOffset {
    pub fn as_const(&self) -> Option<i64> {
        self.0.constant
    }

    pub(crate) fn add(mut left: Self, mut right: Self) -> Self {
        loop {
            crate::instrumentation::record_deterministic_work(1);
            // As in `AddressOffset::add`, constants whose exact sum leaves
            // `i64` stay unfolded.
            if let (Some(a), Some(b)) = (left.as_const(), right.as_const())
                && let Some(sum) = a.checked_add(b)
            {
                return KernelAddressOffset::Constant(sum).into_shared().unwrap();
            }
            if left.as_const() == Some(0) {
                return right;
            }
            if right.as_const() == Some(0) {
                return left;
            }
            if let (KernelAddressOffset::Add([base, trailing]), KernelAddressOffset::Constant(b)) =
                (left.node(), right.node())
                && let Some(a) = trailing.as_const()
                && let Some(sum) = a.checked_add(*b)
            {
                right = KernelAddressOffset::Constant(sum).into_shared().unwrap();
                left = base.clone();
                continue;
            }
            return KernelAddressOffset::Add([left, right])
                .into_shared()
                .unwrap();
        }
    }

    /// A fixed input pair shares one traversal. The callback selects raw or
    /// smart reconstruction and the caller's lexical/state rewrite policy.
    pub(crate) fn try_map_pair<E>(
        roots: &[Self; 2],
        map: impl FnMut(&Self, KernelAddressOffset) -> Result<Self, E>,
    ) -> Result<[Self; 2], E> {
        Self::try_map_roots(roots, |_| None, map)
    }

    pub(crate) fn try_map_root<E>(
        &self,
        map: impl FnMut(&Self, KernelAddressOffset) -> Result<Self, E>,
    ) -> Result<Self, E> {
        self.try_map_root_replacing(|_| None, map)
    }

    /// Replace selected subtrees before visiting their children.
    pub(crate) fn try_map_root_replacing<E>(
        &self,
        replace: impl FnMut(&Self) -> Option<Self>,
        map: impl FnMut(&Self, KernelAddressOffset) -> Result<Self, E>,
    ) -> Result<Self, E> {
        let [root] = Self::try_map_roots(std::array::from_ref(self), replace, map)?;
        Ok(root)
    }

    fn try_map_roots<E, const N: usize>(
        roots: &[Self; N],
        mut replace: impl FnMut(&Self) -> Option<Self>,
        mut map: impl FnMut(&Self, KernelAddressOffset) -> Result<Self, E>,
    ) -> Result<[Self; N], E> {
        let mut results: HashMap<SharedAddressOffset, SharedAddressOffset> = HashMap::new();
        let mut pending: Vec<_> = roots.iter().rev().map(|root| (root, false)).collect();
        while let Some((root, finish)) = pending.pop() {
            if results.contains_key(root) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            if !finish && let Some(replacement) = replace(root) {
                results.insert(root.clone(), replacement);
                continue;
            }
            let node = match root.node() {
                KernelAddressOffset::Add([a, b]) => {
                    if !finish {
                        pending.extend([(root, true), (b, false), (a, false)]);
                        continue;
                    }
                    KernelAddressOffset::Add([results[a].clone(), results[b].clone()])
                }
                node => node.clone(),
            };
            results.insert(root.clone(), map(root, node)?);
        }
        Ok(roots.each_ref().map(|root| results[root].clone()))
    }

    pub(crate) fn visit_pair(roots: &[Self; 2], visit: impl FnMut(&KernelAddressOffset)) {
        Self::visit_pair_in_order(roots, false, visit);
    }

    /// Resource-read collection historically visits each Add right-first;
    /// variable and state readers use left-first. Preserve the caller's order.
    pub(crate) fn visit_pair_in_order(
        roots: &[Self; 2],
        right_first: bool,
        visit: impl FnMut(&KernelAddressOffset),
    ) {
        Self::visit_roots(roots, right_first, visit);
    }

    pub(crate) fn visit_root_in_order(
        &self,
        right_first: bool,
        visit: impl FnMut(&KernelAddressOffset),
    ) {
        Self::visit_roots(std::slice::from_ref(self), right_first, visit);
    }

    fn visit_roots(roots: &[Self], right_first: bool, mut visit: impl FnMut(&KernelAddressOffset)) {
        Self::visit_roots_while(roots, right_first, |node| {
            visit(node);
            true
        });
    }

    pub(crate) fn visit_root_while<'a>(
        &'a self,
        visit: impl FnMut(&'a KernelAddressOffset) -> bool,
    ) -> bool {
        Self::visit_roots_while(std::slice::from_ref(self), false, visit)
    }

    fn visit_roots_while<'a>(
        roots: &'a [Self],
        right_first: bool,
        mut visit: impl FnMut(&'a KernelAddressOffset) -> bool,
    ) -> bool {
        let mut pending: Vec<_> = roots.iter().rev().collect();
        let mut seen = std::collections::HashSet::new();
        while let Some(root) = pending.pop() {
            if !seen.insert(root) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            if !visit(root.node()) {
                return false;
            }
            if right_first {
                pending.extend(root.node().offset_children());
            } else {
                pending.extend(root.node().offset_children().iter().rev());
            }
        }
        true
    }

    pub(crate) fn syntax_equal(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        let mut seen = std::collections::HashSet::new();
        while let Some((a, b)) = pending.pop() {
            if a == b || !seen.insert((a, b)) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            match (a.node(), b.node()) {
                (KernelAddressOffset::Constant(a), KernelAddressOffset::Constant(b)) if a == b => {}
                (KernelAddressOffset::Variable(a), KernelAddressOffset::Variable(b)) if a == b => {}
                (KernelAddressOffset::Add(a), KernelAddressOffset::Add(b)) => {
                    pending.extend(a.iter().zip(b))
                }
                (
                    KernelAddressOffset::Int32Scaled { byte_width: aw, .. },
                    KernelAddressOffset::Int32Scaled { byte_width: bw, .. },
                ) if aw == bw => {
                    if !matches!((a.numeric_index(), b.numeric_index()), (Ok(a), Ok(b)) if a == b) {
                        return false;
                    }
                }
                (
                    KernelAddressOffset::Int64Scaled {
                        byte_width: aw,
                        unsigned: au,
                        ..
                    },
                    KernelAddressOffset::Int64Scaled {
                        byte_width: bw,
                        unsigned: bu,
                        ..
                    },
                ) if aw == bw && au == bu => {
                    if !matches!((a.numeric_index(), b.numeric_index()), (Ok(a), Ok(b)) if a == b) {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    pub(crate) fn exact_index(root: &KernelTerm) -> SharedMachineIntegerTerm {
        KernelAddressOffset::index_key(root).expect("typed shared offset index")
    }

    /// Both constructors use the constants of their own operand view.
    pub(in crate::kernel::primitives) fn equality_value(
        &self,
        other: &Self,
        constant: impl Fn(&Self) -> Option<i64>,
    ) -> Option<bool> {
        match (constant(self), constant(other)) {
            (Some(a), Some(b)) => Some(a == b),
            _ if self.differs_by_residue(other) => Some(false),
            _ => None,
        }
    }

    /// Every scaled index contributes a multiple of its stride. Distinct
    /// constant residues modulo their common divisor rule out equality.
    fn differs_by_residue(&self, other: &Self) -> bool {
        let Some((a, left)) = self.residue_summary() else {
            return false;
        };
        let Some((b, right)) = other.residue_summary() else {
            return false;
        };
        let divisor = gcd(a, b);
        divisor > 1 && (left - right).unsigned_abs() % divisor != 0
    }

    fn residue_summary(&self) -> Option<(u64, i64)> {
        let mut pending = vec![self];
        let mut count = 0;
        let mut divisor = 0;
        let mut constant = 0;
        while let Some(root) = pending.pop() {
            // Count occurrences, including Add nodes, exactly as the native
            // bounded classifier does. Sharing must not widen its admission.
            count += 1;
            crate::instrumentation::record_deterministic_work(1);
            if count > 64 {
                return None;
            }
            match root.node() {
                KernelAddressOffset::Add([a, b]) => pending.extend([b, a]),
                KernelAddressOffset::Constant(value) if value.unsigned_abs() < (1u64 << 48) => {
                    constant += value
                }
                KernelAddressOffset::Int32Scaled { byte_width, .. }
                    if byte_width.unsigned_abs() <= (1u64 << 24) =>
                {
                    divisor = gcd(divisor, byte_width.unsigned_abs())
                }
                _ => return None,
            }
        }
        Some((divisor, constant))
    }
}
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
impl KernelTerm {
    pub fn address_offset_equal_raw(arguments: [SharedAddressOffset; 2]) -> Self {
        Self::intern(
            KernelType::Bool,
            KernelTermNode::AddressOffsetEqual { arguments },
        )
    }
    pub(crate) fn address_offset_equal(arguments: [SharedAddressOffset; 2]) -> Self {
        let [a, b] = &arguments;
        match a.equality_value(b, SharedAddressOffset::as_const) {
            Some(value) => Self::boolean_literal(value),
            None => Self::address_offset_equal_raw(arguments),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::BooleanOperandView as B;

    fn sources() -> Vec<AddressOffset> {
        let mut result = vec![
            AddressOffset::constant(0),
            AddressOffset::constant(1),
            AddressOffset::constant(i64::MAX),
            AddressOffset::variable(Variable(998001)),
        ];
        for width in [0, -8, 4, 1 << 24, (1 << 24) + 1] {
            for bits in [
                crate::kernel::test_terms::int32_literal(0),
                crate::kernel::test_terms::int32_var(Variable(998002)),
            ] {
                result.push(crate::kernel::test_terms::scaled_int32_root(bits, width));
            }
            for unsigned in [false, true] {
                result.push(crate::kernel::test_terms::scaled_int64_root(
                    crate::kernel::test_terms::machine_variable(
                        crate::kernel::MachineIntegerType::Int64,
                        Variable(998003),
                    ),
                    width,
                    unsigned,
                ));
            }
        }
        for n in [30, 31, 32, 33] {
            let mut offset = crate::kernel::test_terms::scaled_int32_root(
                crate::kernel::test_terms::int32_var(Variable(998002)),
                4,
            );
            for _ in 0..n {
                offset = AddressOffset::raw_add(offset, AddressOffset::constant(1));
            }
            result.push(offset);
        }
        result
    }

    #[test]
    fn offset_condition_constructors_preserve_native_reductions_and_residue_limits() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = sources();
        for a in &values {
            let shared = a.shared().clone();
            assert_eq!(shared.as_const(), a.as_const());
            for b in &values {
                let root = KernelTerm::address_offset_equal([shared.clone(), b.shared().clone()]);
                let expected = StoredConditionTerm::address_offset_equal(&a.clone(), &b.clone());
                assert_eq!(
                    KernelTermExport::stored_condition(&root).unwrap(),
                    expected,
                    "a={a:?}, b={b:?}"
                );
            }
        }
    }

    #[test]
    fn offset_equality_refuses_residue_reduction_past_the_occurrence_limit() {
        let index = crate::kernel::test_terms::int32_variable(998004);
        let mut left = crate::kernel::test_terms::scaled_int32_root(index, -4);
        let right = AddressOffset::constant(1);
        for _ in 0..31 {
            left = AddressOffset::raw_add(left, AddressOffset::constant(0));
        }
        assert_eq!(
            StoredConditionTerm::address_offset_equal(&left.clone(), &right.clone()),
            crate::kernel::StoredConditionTerm::constant(false)
        );
        // The extra sum and its zero bring the walk from 63 occurrences to 65.
        let left = AddressOffset::raw_add(left, AddressOffset::constant(0));
        assert_eq!(
            StoredConditionTerm::address_offset_equal(&left.clone(), &right.clone()),
            StoredConditionTerm::written_offset_equal(&left, &right)
        );
    }

    #[test]
    fn offset_conditions_keep_raw_shape_and_substitution_policy() {
        let _session = crate::kernel::VerificationSession::enter();
        for offset in sources() {
            let source = StoredConditionTerm::written_offset_equal(
                &AddressOffset::raw_add(AddressOffset::constant(0), offset),
                &AddressOffset::constant(5),
            );
            let root = KernelTermImport::default().stored_condition(&source);
            assert!(matches!(
                root.node(),
                KernelTermNode::AddressOffsetEqual { .. }
            ));
            assert_eq!(
                format!("{:?}", KernelTermExport::stored_condition(&root).unwrap()),
                format!("{source:?}")
            );
            assert!(B::Shared(&root).syntax_equal(source.operand_view()));
            for from in [Variable(998002), Variable(998099)] {
                let to = crate::kernel::test_terms::int32_literal(3);
                let native = crate::kernel::reasoning::substitute_bitvector_variable_in_condition(
                    &source, from, &to,
                );
                let shared =
                    crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                        &root, from, &to,
                    )
                    .unwrap();
                assert_eq!(
                    format!("{:?}", KernelTermExport::stored_condition(&shared).unwrap()),
                    format!("{native:?}")
                );
            }
            let pointer = Address::symbolic(Variable(998100));
            assert_eq!(
                crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                    &root,
                    Variable(998001),
                    &pointer
                ),
                Some(root)
            );
        }
    }

    #[test]
    fn offset_conditions_preserve_narrow_load_authority_and_wide_exact_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = crate::kernel::SymbolicMemory::new()
            .with_block("offset-condition", 8)
            .with_block("offset-other", 4);
        let after = before.clone().store(
            crate::kernel::SymbolicMemory::global_pointer("offset-other"),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let memory_a = crate::kernel::intern_memory(before);
        let memory_b = crate::kernel::intern_memory(after);
        for wide in [false, true] {
            let condition = |memory| {
                let value = crate::kernel::test_terms::read_root(
                    if wide {
                        crate::kernel::MachineIntegerType::Int64
                    } else {
                        crate::kernel::MachineIntegerType::Int32
                    },
                    memory,
                    Box::new(crate::kernel::SymbolicMemory::global_pointer(
                        "offset-condition",
                    )),
                    if wide {
                        LoadKind::Bits64
                    } else {
                        LoadKind::Int32
                    },
                );
                let offset = if wide {
                    crate::kernel::test_terms::scaled_int64_root(value, 8, false)
                } else {
                    crate::kernel::test_terms::scaled_int32_root(value, 4)
                };
                StoredConditionTerm::written_offset_equal(&offset, &AddressOffset::constant(0))
            };
            let a = condition(ProgramPoint::at(&memory_a));
            let b = condition(ProgramPoint::at(&memory_b));
            let ar = KernelTermImport::default().stored_condition(&a);
            let br = KernelTermImport::default().stored_condition(&b);
            for allowed in [false, true] {
                let loads =
                    |_: crate::kernel::MachineOperandView<'_>,
                     _: crate::kernel::MachineOperandView<'_>| allowed;
                let expected =
                    crate::kernel::assumptions::conditions_equal_with_load_atoms(&a, &b, &loads);
                assert_eq!(
                    crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                        B::Shared(&ar),
                        B::Shared(&br),
                        &loads
                    ),
                    expected
                );
                assert_eq!(
                    crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                        B::Shared(&ar),
                        b.operand_view(),
                        &loads
                    ),
                    expected
                );
                assert!(
                    crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                        B::Shared(&ar),
                        B::Shared(&ar),
                        &loads
                    )
                );
            }
        }
    }
}
