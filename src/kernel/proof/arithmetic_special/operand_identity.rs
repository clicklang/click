//! The certificate's existing bounded structural identity, read from either
//! operand representation. The payload bound counts occurrences, as before;
//! sharing is not permission to admit a previously refused certificate shape.
use super::*;
use crate::kernel::{MachineCastSpelling as Encoding, MachineOperandView as View};

/// Pointer offsets compare the selected written read, while the ordinary
/// scalar certificate matcher can also compare through a registered read name.
pub(super) enum PointerLeaf<'a> {
    Literal(MachineIntegerType, u128),
    Variable(&'a crate::kernel::Variable),
    Read(
        &'a crate::kernel::ProgramPoint,
        &'a Address,
        crate::kernel::LoadKind,
    ),
    Address(&'a Address),
}

pub(super) fn pointer_leaf(view: View<'_>) -> Option<PointerLeaf<'_>> {
    use crate::kernel::KernelTermNode;
    match view {
        View::Shared(root) => match root.node() {
            KernelTermNode::MachineLiteral(_) => {
                let (format, bits) = view.written_literal_bits()?;
                Some(PointerLeaf::Literal(format, bits))
            }
            KernelTermNode::Variable(variable) if root.is_machine_variable() => {
                Some(PointerLeaf::Variable(variable))
            }
            KernelTermNode::MemoryLoad { .. } => {
                let (point, address, kind) = view.borrowed_written_read_parts()?;
                Some(PointerLeaf::Read(point, address, kind))
            }
            KernelTermNode::IntegerAddress { .. } => {
                view.written_integer_address().map(PointerLeaf::Address)
            }
            _ => None,
        },
        View::Old(word) => match word {
            OldMachineTerm::RetainedLiteral(_) => {
                let (format, bits) = view.written_literal_bits()?;
                Some(PointerLeaf::Literal(format, bits))
            }
            OldMachineTerm::RetainedVariable(variable) => {
                Some(PointerLeaf::Variable(variable.variable()))
            }
            OldMachineTerm::MemoryLoad(point, address, kind) => {
                Some(PointerLeaf::Read(point.point(), address.address(), *kind))
            }
            OldMachineTerm::IntegerAddress(address, _) => Some(PointerLeaf::Address(address)),
            _ => None,
        },
    }
}

impl PointerLeaf<'_> {
    pub(super) fn payload(&self) -> Option<usize> {
        match self {
            Self::Literal(..) | Self::Variable(_) => Some(1),
            Self::Read(_, address, _) | Self::Address(address) => {
                1usize.checked_add(pointer_payload(address)?)
            }
        }
    }

    pub(super) fn equal(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Literal(a, x), Self::Literal(b, y)) => literal_equal((*a, *x), (*b, *y)),
            (Self::Variable(a), Self::Variable(b)) => a == b,
            (Self::Read(p, a, k), Self::Read(q, b, l)) => p == q && k == l && address_equal(a, b),
            (Self::Address(a), Self::Address(b)) => address_equal(a, b),
            _ => false,
        }
    }
}

pub(super) fn literal_equal(
    (left, a): (MachineIntegerType, u128),
    (right, b): (MachineIntegerType, u128),
) -> bool {
    use MachineIntegerType as T;
    match (left, right) {
        (T::Int32 | T::UInt32, T::Int32 | T::UInt32) => constant_u32(a) == constant_u32(b),
        (T::Int64, T::Int64) => constant_i64(a) == constant_i64(b),
        (T::UInt64, T::UInt64) => constant_u64(a) == constant_u64(b),
        _ => left == right && a == b,
    }
}

fn unwrap_leaf(view: View<'_>) -> View<'_> {
    match view {
        View::Shared(root) => root
            .machine_conversion_leaf()
            .map(View::Old)
            .unwrap_or(view),
        _ => view,
    }
}

pub(super) fn binary_supported(format: MachineIntegerType, op: MachineBinaryOp) -> bool {
    use MachineBinaryOp::*;
    matches!(
        (format, op),
        (
            MachineIntegerType::Int32,
            Add | Subtract | BitwiseAnd | BitwiseOr | BitwiseXor
        ) | (MachineIntegerType::Int64, Add)
            | (
                MachineIntegerType::UInt64,
                Add | Subtract | Multiply | Divide | Remainder | BitwiseAnd | BitwiseOr
            )
    )
}

fn cast_supported(encoding: Encoding) -> bool {
    matches!(
        encoding,
        Encoding::Generic
            | Encoding::Int64FromUInt32
            | Encoding::UInt64From32
            | Encoding::UInt32From64
    )
}

fn payload(root: View<'_>) -> Option<usize> {
    let mut pending = vec![root];
    let mut total = 0usize;
    while let Some(term) = pending.pop() {
        let term = unwrap_leaf(term);
        if let View::Old(term) = term {
            total = total.checked_add(bitvector_payload(term)?)?;
        } else {
            total = total.checked_add(1)?;
            if term.written_literal_bits().is_some()
                || term.variable().is_some()
                || term.read().is_some()
            {
            } else if let Some((encoding, _, _, operand)) = term.cast() {
                if !cast_supported(encoding) {
                    return None;
                }
                pending.push(operand);
            } else if let Some((format, op, operands)) = term.binary() {
                if !binary_supported(format, op) {
                    return None;
                }
                pending.extend(operands);
            } else {
                return None;
            }
        }
        if total > MAX_TERM_PAYLOAD {
            return None;
        }
    }
    Some(total)
}

// A read is an opaque scalar value, just as its compatibility name was.
// Ignore the observation's format here; the enclosing comparison checks it,
// while the descriptor retains the load kind, state and address.
fn read_identity(view: View<'_>) -> Option<crate::kernel::KernelTerm> {
    match view {
        View::Shared(term) if view.read().is_some() => {
            Some(term.with_machine_observation_type(MachineIntegerType::Int32))
        }
        View::Old(OldMachineTerm::RetainedVariable(variable)) => {
            let variable = variable.variable();
            crate::kernel::eval::registered_scalar_read_term(variable, MachineIntegerType::Int32)
        }
        View::Old(value @ OldMachineTerm::MemoryLoad(..)) => {
            crate::kernel::KernelTermImport::default()
                .machine_arithmetic(MachineIntegerType::Int32, value)
        }
        _ => None,
    }
}

/// Structural equality restricted to precisely the certificate fragment.
/// No identity shortcut may bypass unsupported operators or the payload bound.
pub(super) fn equal(left: View<'_>, right: View<'_>) -> bool {
    if let (View::Old(left), View::Old(right)) = (left, right) {
        return legacy_bitvector_equal(left, right);
    }
    if !payload(left).is_some_and(charge_payload) || !payload(right).is_some_and(charge_payload) {
        return false;
    }
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        let (left, right) = (unwrap_leaf(left), unwrap_leaf(right));
        if let (View::Old(left), View::Old(right)) = (left, right) {
            if !legacy_bitvector_equal(left, right) {
                return false;
            }
            continue;
        }
        if let (Some(PointerLeaf::Literal(a, x)), Some(PointerLeaf::Literal(b, y))) =
            (pointer_leaf(left), pointer_leaf(right))
        {
            if !literal_equal((a, x), (b, y)) {
                return false;
            }
            continue;
        }
        if let (Some(left), Some(right)) = (left.literal(), right.literal()) {
            if !legacy_bitvector_equal(&left, &right) {
                return false;
            }
            continue;
        }
        if left.read().is_some() || right.read().is_some() {
            let (Some(left), Some(right)) = (read_identity(left), read_identity(right)) else {
                return false;
            };
            // A cited premise can retain its written site while a numeric operand
            // observes the same load. The certificate compares the cell and kind.
            if left.scalar_storage_key() != right.scalar_storage_key() {
                return false;
            }
            continue;
        }
        if let (Some(left), Some(right)) = (left.variable(), right.variable()) {
            if left != right {
                return false;
            }
            continue;
        }
        if let (Some((le, ls, ld, l)), Some((re, rs, rd, r))) = (left.cast(), right.cast()) {
            if (le, ls, ld) != (re, rs, rd) || !cast_supported(le) {
                return false;
            }
            pending.push((l, r));
            continue;
        }
        if let (Some((lf, lo, [la, lb])), Some((rf, ro, [ra, rb]))) =
            (left.binary(), right.binary())
        {
            if (lf, lo) != (rf, ro) || !binary_supported(lf, lo) {
                return false;
            }
            pending.push((la, ra));
            pending.push((lb, rb));
            continue;
        }
        return false;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTermExport, KernelTermImport, SharedMachineIntegerTerm, Variable};

    #[test]
    fn shared_certificate_operand_identity_preserves_supported_and_refused_shapes() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::BitwiseAnd,
                MachineBinaryOp::BitwiseOr,
                MachineBinaryOp::BitwiseXor,
            ] {
                let native = OldMachineTerm::written_binary(
                    format,
                    op,
                    OldMachineTerm::var(Variable(997101)),
                    OldMachineTerm::var(Variable(997102)),
                );
                let Some(root) = KernelTermImport::default().machine_arithmetic(format, &native)
                else {
                    continue;
                };
                let shared = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
                let exports = KernelTermExport::machine_export_count();
                let expected = legacy_bitvector_equal(&native, &native);
                assert_eq!(
                    equal(shared.operand_view(), shared.operand_view()),
                    expected,
                    "{format:?} {op:?}"
                );
                assert_eq!(
                    equal(shared.operand_view(), View::Old(&native)),
                    expected,
                    "mixed {format:?} {op:?}"
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!shared.has_boxed_operand());
            }
        }
    }
}
