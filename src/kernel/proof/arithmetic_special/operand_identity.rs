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
    /// An Integer converted to a word is one opaque scalar, compared by its
    /// destination and its Integer root's identity.
    Conversion(MachineIntegerType, &'a crate::kernel::KernelTerm),
}

pub(super) fn pointer_leaf(view: View<'_>) -> Option<PointerLeaf<'_>> {
    if let Some((format, bits)) = view.written_literal_bits() {
        return Some(PointerLeaf::Literal(format, bits));
    }
    if let Some(variable) = view.variable() {
        return Some(PointerLeaf::Variable(variable));
    }
    if let Some((point, address, kind)) = view.written_read_parts() {
        return Some(PointerLeaf::Read(point, address, kind));
    }
    if let Some(address) = view.written_integer_address() {
        return Some(PointerLeaf::Address(address));
    }
    let (destination, operand) = view.integer_conversion()?;
    Some(PointerLeaf::Conversion(destination, operand))
}

impl PointerLeaf<'_> {
    pub(super) fn payload(&self) -> Option<usize> {
        match self {
            Self::Literal(..) | Self::Variable(_) | Self::Conversion(..) => Some(1),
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
            (Self::Conversion(f, a), Self::Conversion(g, b)) => f == g && a == b,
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
        if term.read().is_some() {
            total = total.checked_add(1)?;
        } else if let Some(leaf) = pointer_leaf(term) {
            total = total.checked_add(match leaf {
                PointerLeaf::Address(_) => leaf.payload()?,
                _ => 1,
            })?;
        } else if let Some((encoding, _, _, operand)) = term.cast() {
            if !cast_supported(encoding) {
                return None;
            }
            total = total.checked_add(1)?;
            pending.push(operand);
        } else if let Some((format, op, operands)) = term.binary() {
            if !binary_supported(format, op) {
                return None;
            }
            total = total.checked_add(1)?;
            pending.extend(operands);
        } else {
            return None;
        }
        if total > MAX_TERM_PAYLOAD {
            return None;
        }
    }
    Some(total)
}

// A read is an opaque scalar value. Ignore the observation's format here;
// the enclosing comparison checks it, while the descriptor retains the load
// kind, state and address.
fn read_identity(view: View<'_>) -> Option<crate::kernel::KernelTerm> {
    let View::Shared(term) = view else {
        return None;
    };
    view.read()
        .is_some()
        .then(|| term.with_machine_observation_type(MachineIntegerType::Int32))
}

/// Structural equality restricted to precisely the certificate fragment.
/// No identity shortcut may bypass unsupported operators or the payload bound.
pub(super) fn equal(left: View<'_>, right: View<'_>) -> bool {
    if !payload(left).is_some_and(charge_payload) || !payload(right).is_some_and(charge_payload) {
        return false;
    }
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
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
        if let (Some(left), Some(right)) = (pointer_leaf(left), pointer_leaf(right)) {
            if !left.equal(&right) {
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
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, SharedMachineIntegerTerm, Variable,
    };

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
                let variable = |id| {
                    KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id))
                };
                let root = KernelTerm::machine_binary_shared(
                    format,
                    op,
                    [variable(997101), variable(997102)],
                );
                let shared = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
                let exports = KernelTermExport::machine_export_count();
                let expected = binary_supported(format, op);
                assert_eq!(
                    equal(shared.operand_view(), shared.operand_view()),
                    expected,
                    "{format:?} {op:?}"
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!shared.has_boxed_operand());
            }
        }
    }
}
