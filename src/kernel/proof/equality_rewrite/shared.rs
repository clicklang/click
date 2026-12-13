//! Retained arithmetic reconstruction for exact equality substitution.
//! These are the existing rewrite constructors, not lowering or comparison
//! normalization. In particular, 32-bit sums/differences only fold literals.
use super::*;
use crate::kernel::WrittenMachineRead;
use MachineBinaryOp as O;
use MachineIntegerType as T;

fn literal(term: &KernelTerm) -> Option<OldMachineTerm> {
    MachineOperandView::Shared(term).literal()
}
fn imported(format: T, term: &OldMachineTerm) -> KernelTerm {
    KernelTermImport::default()
        .machine_arithmetic(format, term)
        .expect("arithmetic reconstruction")
}
fn retained(format: T, term: &OldMachineTerm) -> KernelTerm {
    KernelTerm::retained_machine_operand(format, MachineOperandView::Old(term))
}
// Preserve the retained identity when the native rewrite reports no change.
// Native leaves can carry state authority not used by native equality;
// retaining the original on that path also matches the native observation rule.
fn rewrite_retained_leaf(
    term: &KernelTerm,
    rewrite: impl FnOnce(&OldMachineTerm, T) -> OldMachineTerm,
) -> Option<KernelTerm> {
    let original = if matches!(term.node(), KernelTermNode::FloatConvert { .. }) {
        // Selected native rewrite boundary, matching the conversion producer.
        KernelTermExport::machine(term).ok()?
    } else {
        leaf(term)?
    };
    let rewritten = rewrite(&original, format(term));
    // An unchanged variable stays written, as native rewriting keeps it; a
    // re-import would spell a registered load variable as its read.
    if rewritten == original && matches!(term.node(), KernelTermNode::Variable(_)) {
        return Some(term.clone());
    }
    Some(term.rewritten_machine_leaf(format(term), &original, &rewritten))
}
/// How the walker rewrites a leaf it did not match whole. The route is
/// fixed by the leaf's kind and whether its roots may match the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LeafRoute {
    /// No root of the leaf is the source: the leaf is unchanged.
    Unchanged,
    /// The leaf is rewritten through its native reading, under the census
    /// kind of a retiring route where it has one.
    Native(Option<&'static str>),
}

/// A quantified index can retain a numeric read while the tactic names
/// its written point. Their interned roots differ, but the machine source
/// matcher compares reads by version, address and kind. Only route the
/// candidate here. The rewrite still checks the actual occurrence.
fn index_matches_source(index: &KernelTerm, source: &KernelTerm) -> bool {
    if index == source {
        return true;
    }
    match (index.node(), source.node()) {
        (
            KernelTermNode::MemoryLoad {
                point: a,
                address: p,
                kind: k,
                ..
            },
            KernelTermNode::MemoryLoad {
                point: b,
                address: q,
                kind: l,
                ..
            },
        ) => k == l && p == q && a.read_key() == b.read_key(),
        _ => false,
    }
}

/// [`LeafRoute`] for `term`. `is_source` tests an index at its own format.
fn leaf_route(
    term: &KernelTerm,
    from: MachineOperandView<'_>,
    is_source: &mut dyn FnMut(&KernelTerm) -> bool,
) -> LeafRoute {
    match term.node() {
        // A literal is replaced whole, which the walker's identity match
        // decides. Native rewriting also recovers a 64-bit literal that a
        // cast of a cited 32-bit constant folded into.
        // TODO(M5): decide that widening on roots; its written cast
        // spelling has no root constructor yet.
        KernelTermNode::MachineLiteral(_) => {
            if from.written_word32_bits().is_some() && matches!(format(term), T::Int64 | T::UInt64)
            {
                LeafRoute::Native(Some("rewrite_leaf_widening"))
            } else {
                LeafRoute::Unchanged
            }
        }
        KernelTermNode::Variable(variable) => {
            if crate::kernel::is_load_variable(variable) {
                // TODO(M5): rewrite a load variable through its address
                // roots, as a read is.
                LeafRoute::Native(Some("rewrite_leaf_load_variable"))
            } else {
                LeafRoute::Unchanged
            }
        }
        // Native rewriting substitutes only inside the address offset.
        KernelTermNode::MemoryLoad { address, .. }
        | KernelTermNode::IntegerAddress { address, .. } => {
            // TODO(M5): rebuild the offset and read from roots.
            match offset_mentions_source(address.offset(), from, is_source) {
                Some(route) => LeafRoute::Native(Some(route)),
                None => LeafRoute::Unchanged,
            }
        }
        _ => LeafRoute::Native(None),
    }
}

/// Whether a root inside `offset`'s scaled indices, or inside the address
/// offsets of reads among them, may be the source, as the census kind of
/// the native route it takes: it matches the source; it is a call of
/// the source's name (a written call does not import at another observation
/// type, so it has no root to compare; task #69); or it is an opaque leaf
/// whose content no root exposes. The native rewrite decides the last two.
fn offset_mentions_source(
    offset: &crate::kernel::SharedAddressOffset,
    from: MachineOperandView<'_>,
    is_source: &mut dyn FnMut(&KernelTerm) -> bool,
) -> Option<&'static str> {
    let source_call = match from {
        MachineOperandView::Shared(root) => match root.node() {
            KernelTermNode::Call { name, .. } | KernelTermNode::MachineWordCall { name, .. } => {
                Some(name.as_str())
            }
            _ => None,
        },
        MachineOperandView::Old(
            OldMachineTerm::ClickFunctionApplication { name, .. }
            | OldMachineTerm::PureFunctionApplication { name, .. },
        ) => Some(name.as_str()),
        MachineOperandView::Old(_) => None,
    };
    use crate::kernel::KernelAddressOffset as O;
    let mut offsets = vec![offset.clone()];
    let mut roots: Vec<KernelTerm> = Vec::new();
    let mut seen = std::collections::HashSet::new();
    loop {
        if let Some(offset) = offsets.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match offset.node() {
                O::Constant(_) | O::Variable(_) => {}
                O::Add(parts) => offsets.extend(parts.iter().cloned()),
                O::Int32Scaled { value, .. } | O::Int64Scaled { value, .. } => {
                    roots.push(value.clone())
                }
            }
            continue;
        }
        let Some(root) = roots.pop() else {
            return None;
        };
        if !seen.insert(root.id()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        if matches!(root.ty(), KernelType::Program(ty) if T::from_program_type(*ty).is_some())
            && is_source(&root)
        {
            return Some("rewrite_leaf_address");
        }
        let call_name = match root.node() {
            KernelTermNode::Call { name, .. } | KernelTermNode::MachineWordCall { name, .. } => {
                Some(name.as_str())
            }
            _ => None,
        };
        // TODO(M5): decide by identity once a call has one identity (#69).
        if call_name.is_some() && call_name == source_call {
            return Some("rewrite_leaf_address_call");
        }
        if root.children().is_empty()
            && !matches!(
                root.node(),
                KernelTermNode::Variable(_)
                    | KernelTermNode::MachineLiteral(_)
                    | KernelTermNode::IntegerLiteral(_)
                    | KernelTermNode::MemoryLoad { .. }
                    | KernelTermNode::IntegerAddress { .. }
            )
        {
            // TODO(M5): expose these leaves' content as roots.
            return Some(opaque_route(&root));
        }
        if let KernelTermNode::MemoryLoad { address, .. }
        | KernelTermNode::IntegerAddress { address, .. } = root.node()
        {
            offsets.push(address.offset().clone());
        }
        roots.extend(root.children().iter().cloned());
    }
}

/// The census kind of the native route an opaque index root takes, by its
/// node kind.
fn opaque_route(root: &KernelTerm) -> &'static str {
    match root.node() {
        KernelTermNode::WrittenMachine(_) => "rewrite_leaf_address_opaque_written",
        KernelTermNode::MachineObservationInput { .. } => "rewrite_leaf_address_opaque_observation",
        KernelTermNode::ImportedScalar(_) => "rewrite_leaf_address_opaque_imported",
        KernelTermNode::NativeDescriptor(_)
        | KernelTermNode::CallArgument(_)
        | KernelTermNode::ObservedArgument(_) => "rewrite_leaf_address_opaque_argument",
        KernelTermNode::ApplicationCount(_) => "rewrite_leaf_address_opaque_count",
        _ => "rewrite_leaf_address_opaque_other",
    }
}

fn constant(format: T, bits: u64) -> KernelTerm {
    KernelTerm::machine_word(format, u128::from(bits))
}
// The native canonicalizer peels the UInt32 spelling for these slots.
#[track_caller]
pub(super) fn canonical_literal_operand(format: T, operand: KernelTerm) -> KernelTerm {
    if let KernelTermNode::MachineLiteral(literal) = operand.node() {
        crate::instrumentation::record_deterministic_work(1);
        let (written_format, bits) = literal.written_bits();
        if written_format == T::UInt32 {
            use crate::kernel::machine_integer::format_audit::{self, WordIdentity};
            format_audit::record(
                WordIdentity::UInt32ConstantPeeled,
                std::panic::Location::caller(),
            );
            return KernelTerm::written_machine_literal(
                T::Int32,
                u128::from(crate::kernel::constant_u32(bits)),
            )
            .with_machine_observation_type(format);
        }
        return operand.with_machine_observation_type(format);
    }

    // A compatibility input may already hold a literal in its native field.
    literal(&operand)
        .map(|value| imported(format, &value.constant_word32()))
        .unwrap_or(operand)
}

fn word(term: &KernelTerm) -> Option<u32> {
    MachineOperandView::Shared(term).written_word32()
}
fn wide(term: &KernelTerm, format: T) -> Option<u64> {
    let value = term.machine_literal()?;
    match format {
        T::Int64 => value.signed64().map(|v| v as u64),
        T::UInt64 => value.unsigned64(),
        _ => None,
    }
}
fn binary_parts(term: &KernelTerm, format: T, op: O) -> Option<[&KernelTerm; 2]> {
    match term.node() {
        KernelTermNode::MachineBinary {
            format: found,
            operator,
            arguments,
        } if *found == format && *operator == op => Some(arguments.each_ref()),
        _ => None,
    }
}
fn restyle(format: T, term: KernelTerm) -> KernelTerm {
    if let Some(bits) = word(&term) {
        let written = if format == T::UInt32 {
            T::UInt32
        } else {
            T::Int32
        };
        return KernelTerm::machine_word(written, bits.into())
            .with_machine_observation_type(format);
    }
    term.with_machine_observation_type(format)
}

fn restyle_binary_right(format: T, op: O, right: KernelTerm) -> KernelTerm {
    if op.is_shift() && word(&right).is_none() {
        return right;
    }
    restyle(format, right)
}

thread_local! {
    static BINARY: RefCell<HashMap<(T, O, u64, u64), KernelTerm>> = Default::default();
    static STATIC: RefCell<HashMap<u64, bool>> = Default::default();
    static REWRITTEN: RefCell<HashMap<(KernelTerm, KernelTerm, u64), KernelTerm>> = Default::default();
}
pub(in crate::kernel) fn clear() {
    BINARY.with(|cache| cache.borrow_mut().clear());
    STATIC.with(|cache| cache.borrow_mut().clear());
    REWRITTEN.with(|cache| cache.borrow_mut().clear());
}

pub(in crate::kernel::proof) fn binary(
    format: T,
    op: O,
    left: KernelTerm,
    right: KernelTerm,
) -> KernelTerm {
    let key = (format, op, left.id(), right.id());
    if let Some(found) = BINARY.with(|cache| cache.borrow().get(&key).cloned()) {
        return found;
    }
    let result = binary_uncached(format, op, left, right);
    BINARY.with(|cache| cache.borrow_mut().insert(key, result.clone()));
    result
}
fn binary_uncached(format: T, op: O, mut left: KernelTerm, mut right: KernelTerm) -> KernelTerm {
    crate::instrumentation::record_deterministic_work(1);
    // Lowering folds an operation on two written literals.
    if let Some(folded) = KernelTerm::literal_machine_binary(format, op, &left, &right) {
        return folded;
    }
    let raw = |left, right| KernelTerm::machine_binary_shared(format, op, [left, right]);
    if matches!(format, T::Int32 | T::UInt32) {
        if matches!(op, O::Add | O::Subtract) {
            return match (word(&left), word(&right)) {
                (Some(a), Some(b)) => constant(
                    format,
                    u64::from(if op == O::Add {
                        a.wrapping_add(b)
                    } else {
                        a.wrapping_sub(b)
                    }),
                ),
                _ => raw(left, right),
            };
        }
        left = restyle(format, left);
        right = restyle_binary_right(format, op, right);
        let (a, b) = (word(&left), word(&right));
        match op {
            O::Multiply => match (a, b) {
                (Some(a), Some(b)) => return constant(format, u64::from(a.wrapping_mul(b))),
                (_, Some(1)) => return left,
                (Some(1), _) => return right,
                (_, Some(0)) | (Some(0), _) => return constant(format, 0),
                _ => {}
            },
            O::BitwiseAnd => match (a, b) {
                (Some(a), Some(b)) => return constant(format, u64::from(a & b)),
                (_, Some(u32::MAX)) => return left,
                (Some(u32::MAX), _) => return right,
                (_, Some(0)) | (Some(0), _) => return constant(format, 0),
                _ if left == right => return left,
                _ => {}
            },
            O::ShiftLeft => match (a, b) {
                (Some(a), Some(b)) if b < 32 => {
                    return constant(format, u64::from(a.wrapping_shl(b)));
                }
                (_, Some(0)) => return left,
                _ => {}
            },
            O::Divide | O::Remainder | O::ShiftRight => {
                if let (Some(a), Some(b)) = (left.machine_literal(), right.machine_literal()) {
                    return KernelTerm::checked_word32_literal_binary(
                        format,
                        op,
                        (&left, &a),
                        (&right, &b),
                    );
                }
            }
            _ => {} // Every other 32-bit binary rewrite is a raw node.
        }
        return raw(left, right);
    }
    if let (Some(a), Some(b)) = (left.machine_literal(), right.machine_literal()) {
        if matches!(format, T::Int64 | T::UInt64) {
            return KernelTerm::checked_wide_literal_binary(format, op, (&left, &a), (&right, &b));
        }
        return match a.logical_result(format, op, &b) {
            Some(bits) => KernelTerm::machine_word(format, bits),
            None => raw(left, right),
        };
    }
    let (a, b) = (wide(&left, format), wide(&right, format));
    if matches!(format, T::Int64 | T::UInt64) && op == O::Multiply {
        match (a, b) {
            (_, Some(1)) => return left,
            (Some(1), _) => return right,
            (_, Some(0)) | (Some(0), _) => return constant(format, 0),
            _ => {}
        }
    }
    if format == T::Int64 && op == O::Subtract && left == right {
        return constant(format, 0);
    }
    if format != T::UInt64 {
        return raw(left, right);
    }
    match op {
        O::Add | O::Subtract => {
            if b == Some(0) {
                return left;
            }
            if op == O::Add && a == Some(0) {
                return right;
            }
            if op == O::Subtract
                && MachineOperandView::Shared(&left)
                    .variable()
                    .zip(MachineOperandView::Shared(&right).variable())
                    .is_some_and(|(a, b)| a == b)
            {
                return constant(format, 0);
            }
            let opposite = if op == O::Add { O::Subtract } else { O::Add };
            if let (Some([inner, taken]), Some(b)) = (binary_parts(&left, format, opposite), b)
                && wide(taken, format) == Some(b)
            {
                return inner.clone();
            }
        }
        O::BitwiseAnd => {
            if let (Some([inner_left, inner_right]), Some(outer)) =
                (binary_parts(&left, format, O::BitwiseAnd), b)
            {
                let next = match (wide(inner_left, format), wide(inner_right, format)) {
                    (None, Some(mask)) => Some((inner_left, mask)),
                    (Some(mask), None) => Some((inner_right, mask)),
                    _ => None,
                };
                if let Some((inner, mask)) = next {
                    return binary(format, op, inner.clone(), constant(format, mask & outer));
                }
            }
            if a == Some(0) || b == Some(0) {
                return constant(format, 0);
            }
            if let (Some([inner_left, inner_right]), Some(mask)) =
                (binary_parts(&left, format, O::BitwiseOr), b)
            {
                let next = match (wide(inner_left, format), wide(inner_right, format)) {
                    (None, Some(value)) => Some((inner_left, value)),
                    (Some(value), None) => Some((inner_right, value)),
                    _ => None,
                };
                if let Some((inner, value)) = next {
                    return binary(
                        format,
                        O::BitwiseOr,
                        binary(format, O::BitwiseAnd, inner.clone(), constant(format, mask)),
                        constant(format, value & mask),
                    );
                }
            }
        }
        O::BitwiseOr => {
            if let (Some([x, y]), Some(value)) = (binary_parts(&left, format, O::BitwiseAnd), b)
                && wide(x, format)
                    .or_else(|| wide(y, format))
                    .is_some_and(|mask| mask & !value == 0)
            {
                return constant(format, value);
            }
            if a == Some(0) {
                return right;
            }
            if b == Some(0) {
                return left;
            }
        }
        _ => {}
    }
    raw(left, right)
}

pub(super) fn unary(format: T, op: MachineUnaryOp, operand: KernelTerm) -> KernelTerm {
    if matches!(format, T::Int32 | T::UInt32) {
        let operand = match MachineOperandView::Shared(&operand).written_literal_bits() {
            Some((T::UInt32, bits)) => {
                KernelTerm::int32_literal(bits as u32).with_machine_observation_type(format)
            }
            Some(_) => operand.with_machine_observation_type(format),
            None => operand,
        };
        return KernelTerm::machine_unary_shared(format, op, operand);
    }
    if let Some(bits) = operand
        .machine_literal()
        .and_then(|v| v.complement_at(format))
    {
        return KernelTerm::machine_word(format, bits);
    }
    KernelTerm::machine_unary_shared(format, op, operand)
}

fn leaf(term: &KernelTerm) -> Option<OldMachineTerm> {
    if let Some(variable) = MachineOperandView::Shared(term).variable() {
        Some(OldMachineTerm::var(*variable))
    } else {
        literal(term)
            .or_else(|| term.machine_read_leaf().cloned())
            .or_else(|| term.machine_conversion_leaf().cloned())
    }
}
fn format(term: &KernelTerm) -> T {
    let KernelType::Program(ty) = term.ty() else {
        unreachable!("shared machine carrier")
    };
    T::from_program_type(*ty).expect("machine format")
}
fn children(term: &KernelTerm) -> Vec<&KernelTerm> {
    match term.node() {
        KernelTermNode::MachineWordCall { arguments, .. } => arguments.iter().collect(),
        KernelTermNode::If { arguments } => arguments[1..].iter().collect(),
        KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
        KernelTermNode::MachineUnary { operand, .. }
        | KernelTermNode::MachineCast { operand, .. } => vec![operand],
        _ => vec![],
    }
}

fn legacy_cast_literal(
    encoding: MachineCastSpelling,
    source: T,
    destination: T,
    literal: &crate::kernel::KernelMachineLiteral,
) -> Option<KernelTerm> {
    if encoding.legacy_formats() != Some((source, destination)) {
        return None;
    }
    if encoding == MachineCastSpelling::UInt32From64 {
        // The legacy low word is written as Word32.
        return Some(
            KernelTerm::int32_literal(literal.signed64()? as u32)
                .with_machine_observation_type(destination),
        );
    }
    let bits = literal
        .constant_at(source)?
        .convert_modulo(destination.format())
        .bits();
    Some(KernelTerm::machine_word(destination, bits))
}

fn cast(
    encoding: MachineCastSpelling,
    source: T,
    destination: T,
    operand: KernelTerm,
) -> KernelTerm {
    if encoding == MachineCastSpelling::Generic {
        operand.checking_machine_cast_preserving_sign_pairs(source, destination)
    } else if let Some(literal) = MachineOperandView::Shared(&operand).written_literal() {
        if let Some(result) = legacy_cast_literal(encoding, source, destination, &literal) {
            return result;
        }
        // Substitution can leave a literal with the destination's spelling
        // or a width the legacy constructor deliberately leaves under a cast.
        let (written_source, written_destination) = encoding.legacy_formats().expect("legacy cast");
        if let Some(result) =
            legacy_cast_literal(encoding, written_source, written_destination, &literal)
        {
            return result.with_machine_observation_type(destination);
        }
        let (format, bits) = literal.written_bits();
        let written = KernelTerm::written_machine_literal(format, bits);
        if format == written_destination && matches!(written_destination, T::Int64 | T::UInt64) {
            return written.with_machine_observation_type(destination);
        }
        KernelTerm::machine_cast_shared(
            encoding,
            written_source,
            written_destination,
            written.with_machine_observation_type(written_source),
        )
        .with_machine_observation_type(destination)
    } else {
        operand.checking_legacy_machine_conversion(source, destination)
    }
}

/// The framed-transport walker uses raw 32-bit operators and the existing
/// checked constructors for other widths and casts, just like its native path.
fn transport_binary(format: T, op: O, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    transport_binary_comparing(
        format,
        op,
        left,
        right,
        crate::kernel::shared_machine_syntax_equal,
    )
}

fn transport_binary_comparing(
    format: T,
    op: O,
    left: KernelTerm,
    right: KernelTerm,
    equal: fn(&KernelTerm, &KernelTerm) -> bool,
) -> KernelTerm {
    if matches!(format, T::Int32 | T::UInt32) {
        return KernelTerm::machine_binary_shared(
            format,
            op,
            [
                restyle(format, left),
                restyle_binary_right(format, op, right),
            ],
        );
    }
    if matches!(format, T::Int64 | T::UInt64)
        && let (Some(a), Some(b)) = (left.machine_literal(), right.machine_literal())
    {
        return KernelTerm::checked_wide_literal_binary(format, op, (&left, &a), (&right, &b));
    }
    if format == T::Int64 && op == O::Subtract && equal(&left, &right) {
        return constant(format, 0);
    }
    let number = |node: &KernelTerm| match format {
        T::Int64 => MachineOperandView::Shared(node)
            .int64_constant()
            .map(|v| v as u64),
        T::UInt64 => MachineOperandView::Shared(node).uint64_constant(),
        _ => None,
    };
    let (a, b) = (number(&left), number(&right));
    if matches!(format, T::Int64 | T::UInt64)
        && matches!(op, O::ShiftLeft | O::ShiftRight)
        && let (Some(a), Some(count)) = (a, right.machine_literal())
    {
        let value = crate::kernel::KernelMachineLiteral::from_term_bits(format, u128::from(a));
        return KernelTerm::checked_wide_literal_binary(
            format,
            op,
            (&left, &value),
            (&right, &count),
        );
    }
    if op == O::Multiply {
        match (a, b) {
            (_, Some(1)) => return left,
            (Some(1), _) => return right,
            (Some(0), _) | (_, Some(0)) => return constant(format, 0),
            _ => {}
        }
    }
    if format == T::UInt64 {
        match op {
            O::BitwiseAnd => {
                if a == Some(0) || b == Some(0) {
                    return constant(format, 0);
                }
                if let Some(mask) = b {
                    for inner_op in [O::BitwiseAnd, O::BitwiseOr] {
                        if let Some([x, y]) = binary_parts(&left, format, inner_op) {
                            let selected = match (number(x), number(y)) {
                                (None, Some(c)) => Some((x, c)),
                                (Some(c), None) => Some((y, c)),
                                _ => None,
                            };
                            if let Some((base, c)) = selected {
                                if inner_op == O::BitwiseAnd {
                                    return transport_binary(
                                        format,
                                        op,
                                        base.clone(),
                                        constant(format, c & mask),
                                    );
                                }
                                let masked = transport_binary(
                                    format,
                                    op,
                                    base.clone(),
                                    constant(format, mask),
                                );
                                return transport_binary(
                                    format,
                                    O::BitwiseOr,
                                    masked,
                                    constant(format, c & mask),
                                );
                            }
                        }
                    }
                }
            }
            O::BitwiseOr => {
                if let Some(c) = b
                    && let Some([x, y]) = binary_parts(&left, format, O::BitwiseAnd)
                    && let Some(mask) = number(x).or_else(|| number(y))
                    && mask & !c == 0
                {
                    return constant(format, c);
                }
                if a == Some(0) {
                    return right;
                }
                if b == Some(0) {
                    return left;
                }
            }
            _ => {}
        }
    }
    if format == T::UInt64 && matches!(op, O::Add | O::Subtract) {
        if wide(&right, format) == Some(0) {
            return left;
        }
        if op == O::Add && wide(&left, format) == Some(0) {
            return right;
        }
    }
    if matches!(format, T::Int64 | T::UInt64)
        && let (Some(a), Some(b)) = (a, b)
        && !matches!(op, O::ShiftLeft | O::ShiftRight)
    {
        // Shift constructors require an actual literal count. Other wide
        // operators read cached constants, including opaque native leaves.
        let x = constant(format, a);
        let y = constant(format, b);
        let (a, b) = (x.machine_literal().unwrap(), y.machine_literal().unwrap());
        return KernelTerm::checked_wide_literal_binary(format, op, (&x, &a), (&y, &b));
    }
    binary(format, op, left, right)
}

pub(in crate::kernel) fn transport_node(
    node: &KernelTerm,
    children: &[KernelTerm],
) -> Option<KernelTerm> {
    Some(
        match node.node() {
            KernelTermNode::MachineWordCall { name, .. } => {
                KernelTerm::machine_word_call(format(node), name.clone(), children.to_vec())
            }
            KernelTermNode::Fold(fold) => crate::kernel::KernelFold {
                index: fold.index,
                accumulator: fold.accumulator,
                item: fold.item,
                arguments: <&[KernelTerm; 4]>::try_from(children).ok()?.clone(),
                names: fold.names.clone(),
            }
            .into_term(),
            KernelTermNode::If { arguments } => {
                let [left, right] = children else { return None };
                KernelTerm::machine_if_shared(
                    format(node),
                    [arguments[0].clone(), left.clone(), right.clone()],
                )
            }
            KernelTermNode::MachineBinary {
                format, operator, ..
            } => {
                let [left, right] = children else { return None };
                transport_binary(*format, *operator, left.clone(), right.clone())
            }
            KernelTermNode::MachineUnary {
                format, operator, ..
            } => {
                let operand = children.first()?;
                let view = MachineOperandView::Shared(operand);
                let wide = match format {
                    T::Int64 => view.int64_constant().map(|v| v as u64),
                    T::UInt64 => view.uint64_constant(),
                    _ => None,
                };
                match wide {
                    Some(bits) => constant(*format, !bits),
                    None => unary(*format, *operator, operand.clone()),
                }
            }
            KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                ..
            } => {
                let operand = children.first()?;
                let literal = MachineOperandView::Shared(operand).written_literal();
                if let Some(result) = literal.and_then(|literal| {
                    legacy_cast_literal(*encoding, *source, *destination, &literal)
                }) {
                    result
                } else if let Some(native) = leaf(operand) {
                    retained(
                        *destination,
                        &encoding.unary(*source, *destination).build(native),
                    )
                } else {
                    cast(*encoding, *source, *destination, operand.clone())
                }
            }
            _ => return None,
        }
        .with_machine_observation_type(format(node)),
    )
}

mod exact_normalization;
pub(crate) use exact_normalization::{normalize_node, normalize_selected_node};

/// Canonicalize an exact held read without opening its compatibility word.
fn canonical_held_read(term: &KernelTerm, read: &WrittenMachineRead) -> Option<KernelTerm> {
    use crate::kernel::memory_history::CanonicalReadValue;

    let format = format(term);
    match crate::kernel::eval::canonical_selected_read_value(read)? {
        CanonicalReadValue::RetainedRead(_, selected) => {
            // Native memory words compare the load and kind. A no-op keeps
            // the producer's original selection, even if canonical lookup
            // returned a different point for the same load.
            if selected.borrowed_identity() == read.borrowed_identity() {
                Some(term.clone())
            } else {
                Some(KernelTerm::from_owned_machine_read(format, selected))
            }
        }
        CanonicalReadValue::RetainedOperand(operand) => Some(
            KernelTerm::written_machine_operand_view(format, operand.operand_view()),
        ),
        CanonicalReadValue::Written(_) => None,
    }
}

/// Existing load canonicalization over a retained carrier. Operator rebuilding
/// is raw, except generic casts, exactly as in the native canonical walk.
fn canonical(root: &KernelTerm) -> Option<(HashMap<u64, KernelTerm>, HashMap<u64, bool>)> {
    let mut values = HashMap::<u64, KernelTerm>::new();
    let mut loads = HashMap::<u64, bool>::new();
    let mut pending = vec![(root, false)];
    while let Some((term, finish)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return None;
        }
        if values.contains_key(&term.id()) {
            continue;
        }
        let nodes = children(term);
        if !finish && !nodes.is_empty() {
            pending.push((term, true));
            pending.extend(nodes.into_iter().map(|child| (child, false)));
            continue;
        }
        // The native canonicalizer leaves mixed calls and their exact
        // argument descriptors intact, just as it does scoped matches.
        let opaque = matches!(
            term.node(),
            KernelTermNode::Fold(_) | KernelTermNode::Match(_) | KernelTermNode::Call { .. }
        ) || term.captured_machine_application().is_some()
            || matches!(term.node(), KernelTermNode::MachineObservationInput { observation, .. }
                if observation.captured_machine_application().is_some())
            || matches!(
                term.node().written_word_slot(),
                Some(WrittenWordSlot::MixedCall(_))
            );
        let held_read = term
            .owned_integer_read()
            .filter(|read| read.is_registered_at_format(format(term)));
        let has_load = if opaque || held_read.is_some() {
            true
        } else if matches!(term.node(), KernelTermNode::FloatConvert { .. }) {
            crate::kernel::eval::operand_mentions_a_memory_load(MachineOperandView::Shared(term))
        } else if !nodes.is_empty() || matches!(term.node(), KernelTermNode::MachineWordCall { .. })
        {
            nodes.iter().any(|node| loads[&node.id()])
        } else {
            leaf(term).is_some_and(|value| crate::kernel::eval::term_mentions_a_memory_load(&value))
        };
        let has_load = has_load
            || if let KernelTermNode::If { arguments } = term.node() {
                crate::kernel::eval::shared_condition_mentions_a_memory_load(&arguments[0])
            } else {
                false
            };
        loads.insert(term.id(), has_load);
        let value = match term.node() {
            _ if opaque => term.clone(),
            KernelTermNode::MachineWordCall { name, arguments }
                if arguments.len() != 1
                    || crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name).is_none() =>
            {
                KernelTerm::machine_word_call(
                    format(term),
                    name.clone(),
                    arguments.iter().map(|arg| values[&arg.id()].clone()).collect(),
                )
            }
            KernelTermNode::If { arguments } => {
                let guard_view = BooleanOperandView::Shared(&arguments[0]);
                let guard = if guard_view.is_bool_value_form() {
                    arguments[0].clone()
                } else {
                    let field = if guard_view.overflow().is_some()
                        || guard_view.float_predicate().is_some()
                        || guard_view.algebraic_equality().is_some()
                    {
                        guard_view.stored_field()
                    } else {
                        StoredConditionTerm::from_root(arguments[0].clone())?
                    };
                    let guard = OldMachineTerm::BoolCast {
                        to: T::UInt8,
                        value: field,
                    };
                    let rewritten = crate::kernel::eval::canonical_term(&guard);
                    if rewritten == guard {
                        arguments[0].clone()
                    } else {
                        KernelTermImport::default().truth_of_bool_word(&rewritten)
                    }
                };
                KernelTerm::machine_if_shared(
                    format(term),
                    [
                        guard,
                        values[&arguments[1].id()].clone(),
                        values[&arguments[2].id()].clone(),
                    ],
                )
            }
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            } => {
                let [mut a, mut b] = arguments.each_ref().map(|t| values[&t.id()].clone());
                if matches!(format, T::Int32 | T::UInt32) {
                    a = restyle(*format, a);
                    b = restyle(*format, b);
                }
                KernelTerm::machine_binary_shared(*format, *operator, [a, b])
            }
            KernelTermNode::MachineUnary {
                format,
                operator,
                operand,
            } => {
                let mut operand = values[&operand.id()].clone();
                if matches!(format, T::Int32 | T::UInt32) {
                    operand = canonical_literal_operand(*format, operand);
                }
                KernelTerm::machine_unary_shared(*format, *operator, operand)
            }
            KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => {
                let operand = values[&operand.id()].clone();
                if *encoding == MachineCastSpelling::Generic {
                    cast(*encoding, *source, *destination, operand)
                } else {
                    let operand = if matches!(
                        encoding,
                        MachineCastSpelling::Int64From32
                            | MachineCastSpelling::UInt64From32
                            | MachineCastSpelling::Int64FromUInt32
                            | MachineCastSpelling::UInt64FromInt32
                    ) {
                        canonical_literal_operand(*source, operand)
                    } else {
                        operand
                    };
                    KernelTerm::machine_cast_shared(*encoding, *source, *destination, operand)
                }
            }
            _ => held_read
                .and_then(|read| canonical_held_read(term, &read))
                .or_else(|| rewrite_retained_leaf(term, |leaf, _| crate::kernel::eval::canonical_term(leaf)))?,
        }
        .with_machine_observation_type(format(term));
        values.insert(term.id(), value);
    }
    Some((values, loads))
}

pub(in crate::kernel) fn canonical_index(
    value: &SharedMachineIntegerTerm,
) -> Option<SharedMachineIntegerTerm> {
    let shared = value.shared_operand();
    // A held read is neither a literal nor a variable. The compatibility
    // operand view would open its word just to check for those two forms.
    if shared.is_none_or(|root| root.owned_integer_read().is_none()) {
        let operand = value.operand_view();
        if operand
            .variable()
            .is_some_and(|variable| !crate::kernel::is_load_variable(variable))
            || operand.written_literal_bits().is_some()
        {
            return Some(value.clone());
        }
    }
    if let Some(root) = shared {
        let (mut nodes, _) = canonical(root)?;
        SharedMachineIntegerTerm::from_shared(value.ty(), nodes.remove(&root.id())?)
    } else {
        Some(SharedMachineIntegerTerm::index(
            value.ty(),
            crate::kernel::eval::canonical_term(value.retained_written_operand()?),
        ))
    }
}

fn rewrite_guard(
    root: &KernelTerm,
    from: &KernelTerm,
    to: &KernelTerm,
    rewrite_leaf: &dyn Fn(&OldMachineTerm, T) -> OldMachineTerm,
) -> Option<KernelTerm> {
    // A whole-guard rewrite of its written byte cast selects the replacement
    // guard directly. The native leaf rule would substitute the cast and
    // immediately unpack the same stored guard.
    if let KernelTermNode::BoolCast {
        destination: T::UInt8,
        operand: selected,
    } = from.node()
        && selected == root
        && let KernelTermNode::BoolCast { operand, .. } = to.node()
    {
        return Some(operand.clone());
    }
    if matches!(root.node(), KernelTermNode::Call { .. }) {
        let guard = OldMachineTerm::BoolCast {
            to: T::UInt8,
            value: StoredConditionTerm::from_root(root.clone())?,
        };
        if super::matches_rewrite_source(
            &guard,
            &MachineOperandView::Shared(from).written_predicate_operand(),
        ) {
            let to = MachineOperandView::Shared(to).written_predicate_operand();
            return Some(if to.as_ref() == &guard {
                root.clone()
            } else {
                KernelTermImport::default().truth_of_bool_word(&to)
            });
        }
        let call = KernelTermExport::written_boolean_call(root).ok()?;
        return Some(super::super::term_rewrite::TermRewrite::rewrite_call_guard(
            root, &call, from, to,
        ));
    }
    // The guard's byte conversion is rewritten as the walker rewrites any
    // Boolean conversion: a whole-guard source matches at its root, and
    // otherwise the shared walker substitutes beneath it.
    let cast = KernelTerm::bool_cast(T::UInt8, root.clone()).ok()?;
    let rewritten = rewrite(&cast, from, to, rewrite_leaf)?;
    Some(if rewritten == cast {
        root.clone()
    } else if let KernelTermNode::BoolCast { operand, .. } = rewritten.node() {
        operand.clone()
    } else if let Some((_, bits)) = MachineOperandView::Shared(&rewritten).written_literal_bits() {
        KernelTerm::boolean_literal(bits & 0xff != 0)
    } else {
        KernelTerm::nonzero_byte(rewritten.with_machine_observation_type(T::UInt8))
    })
}

/// The only native callback receives an atomic leaf, including a retained
/// Integer-conversion payload. Shared arithmetic is matched and rebuilt here.
/// Opaque native replacements remain exact leaves beneath shared parents.
pub(super) fn rewrite<'a>(
    root: &KernelTerm,
    from_root: &'a KernelTerm,
    to_root: &'a KernelTerm,
    rewrite_leaf: impl Fn(&OldMachineTerm, T) -> OldMachineTerm,
) -> Option<KernelTerm> {
    // A read pattern can match the numeric value stored at its selected
    // point. Use that read descriptor for the same canonical lookup as a
    // written read; the replacement still names its original producer.
    // TODO(M5-delete): the canonical lookup reads the source root.
    let from = match from_root.machine_read_leaf() {
        Some(read) => MachineOperandView::Old(read),
        None => MachineOperandView::Shared(from_root),
    };
    let from_has_load = match from {
        MachineOperandView::Shared(root)
            if let KernelTermNode::BoolCast { operand, .. } = root.node() =>
        {
            crate::kernel::eval::shared_condition_mentions_a_memory_load(operand)
        }
        _ => crate::kernel::eval::operand_mentions_a_memory_load(from),
    };
    // A load-free compound source cannot be a literal or an ordinary variable.
    // Preserve those siblings without asking the written leaf walker for the pattern.
    let shared_compound = matches!(from, MachineOperandView::Shared(_))
        && !from_has_load
        && from.variable().is_none()
        && match from {
            MachineOperandView::Shared(root)
                if matches!(root.node(), KernelTermNode::MachineLiteral(_)) =>
            {
                crate::instrumentation::record_deterministic_work(1);
                false
            }
            _ => from.literal().is_none(),
        };
    let root_has_load = root.has_machine_reads()
        || if root.has_machine_conversions() {
            crate::kernel::shared_machine_conversion_leaves(root, || {
                !crate::instrumentation::deadline_exceeded()
            })?
            .iter()
            .any(|(_, node)| match node.node() {
                KernelTermNode::Fold(_)
                | KernelTermNode::Match(_)
                | KernelTermNode::IntegerToMachine { .. } => true,
                KernelTermNode::BoolCast { operand, .. } => {
                    crate::kernel::eval::shared_condition_mentions_a_memory_load(operand)
                }
                KernelTermNode::FloatConvert { .. } => {
                    crate::kernel::eval::operand_mentions_a_memory_load(MachineOperandView::Shared(
                        node,
                    ))
                }
                _ => node
                    .machine_conversion_leaf()
                    .is_some_and(crate::kernel::eval::term_mentions_a_memory_load),
            })
        } else {
            false
        };
    let canonical_values = if from_has_load || root_has_load {
        Some(canonical(root)?)
    } else {
        None
    };
    let canonical_native;
    let canonical_shared;
    let canonical_from = if canonical_values.is_some() {
        Some(match from {
            MachineOperandView::Old(written) => {
                canonical_native = crate::kernel::eval::canonical_term(written);
                MachineOperandView::Old(&canonical_native)
            }
            MachineOperandView::Shared(_) if !from_has_load => from,
            MachineOperandView::Shared(root) => {
                canonical_shared = canonical(root)?.0.remove(&root.id())?;
                MachineOperandView::Shared(&canonical_shared)
            }
        })
    } else {
        None
    };
    let mut opaque_sources = super::super::machine_source_match::MachineSourceMatcher::new(from);
    let mut opaque_canonical_sources =
        canonical_from.map(super::super::machine_source_match::MachineSourceMatcher::new);
    let source_root = |ty, operand| match operand {
        MachineOperandView::Old(written) => {
            KernelTermImport::default().machine_arithmetic(ty, written)
        }
        MachineOperandView::Shared(root) => Some(root.with_machine_observation_type(ty)),
    };
    let mut sources = HashMap::<T, Option<KernelTerm>>::new();
    let mut canonical_sources = HashMap::<T, Option<KernelTerm>>::new();
    let mut replacements = HashMap::<T, KernelTerm>::new();
    let mut values = HashMap::<u64, KernelTerm>::new();
    let mut pending = vec![(root, false)];
    while let Some((term, finish)) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return Some(root.clone());
        }
        if values.contains_key(&term.id()) {
            continue;
        }
        let ty = format(term);
        let source = sources.entry(ty).or_insert_with(|| source_root(ty, from));
        let direct_match = source.as_ref() == Some(term)
            || super::same_address_observation(MachineOperandView::Shared(term), from)
            || (root.has_machine_conversions()
                && (source.is_none()
                    || matches!(from, MachineOperandView::Shared(value) if value.has_machine_conversions()))
                && opaque_sources.matches(ty, term)?);
        let cache_key = if canonical_values.is_none() && static_syntax(term)? {
            source.clone().map(|from| {
                let to = replacements
                    .entry(ty)
                    .or_insert_with(|| to_root.with_machine_observation_type(ty))
                    .clone();
                (from, to, term.id())
            })
        } else {
            None
        };
        if let Some(found) = cache_key
            .as_ref()
            .and_then(|key| REWRITTEN.with(|cache| cache.borrow().get(key).cloned()))
        {
            values.insert(term.id(), found);
            continue;
        }
        let canonical_match = if let Some(from) = canonical_from {
            let (values, loads) = canonical_values.as_ref().expect("canonical source");
            if from_has_load || loads[&term.id()] {
                let source = canonical_sources
                    .entry(ty)
                    .or_insert_with(|| source_root(ty, from));
                match source {
                    Some(source) if Some(&*source) == values.get(&term.id()) => true,
                    _ => opaque_canonical_sources
                        .as_mut()
                        .expect("canonical matcher")
                        .matches(ty, &values[&term.id()])?,
                }
            } else {
                false
            }
        } else {
            false
        };
        if direct_match || canonical_match {
            let replacement = replacements
                .entry(ty)
                .or_insert_with(|| to_root.with_machine_observation_type(ty))
                .clone();
            values.insert(term.id(), replacement);
            continue;
        }
        let nodes = children(term);
        if !finish && !nodes.is_empty() {
            pending.push((term, true));
            pending.extend(nodes.into_iter().map(|child| (child, false)));
            continue;
        }
        let value = match term.node() {
            KernelTermNode::MachineWordCall { name, arguments } => KernelTerm::machine_word_call(
                ty,
                name.clone(),
                arguments
                    .iter()
                    .map(|arg| values[&arg.id()].clone())
                    .collect(),
            ),
            KernelTermNode::Match(matched) => {
                let mut rewrite =
                    super::super::term_rewrite::TermRewrite::for_bits(from_root, to_root);
                match rewrite.retained_match(matched) {
                    Ok(matched) => match rewrite.reduce_retained_match(&matched) {
                        Ok(Some(value)) => value,
                        Ok(None) => matched.into_term(),
                        Err(_) => term.clone(),
                    },
                    Err(_) => term.clone(),
                }
            }
            KernelTermNode::Fold(fold) => {
                let mut rewrite =
                    super::super::term_rewrite::TermRewrite::for_bits(from_root, to_root);
                match rewrite.retained_fold(fold) {
                    Ok(fold) => fold.into_term(),
                    Err(_) => term.clone(),
                }
            }
            // A call or Boolean conversion is rewritten by the shared walker,
            // as its native leaf was, without exporting it. A refused
            // occurrence stays as it was.
            KernelTermNode::Call { .. } | KernelTermNode::BoolCast { .. } => {
                let mut rewrite =
                    super::super::term_rewrite::TermRewrite::for_bits(from_root, to_root);
                let value = rewrite.shared_machine_operand(term);
                match value {
                    Some(value) if rewrite.refusal().is_none() => value,
                    // A declined walk still reads the refusal it may carry.
                    _ => {
                        let _ = rewrite.refusal();
                        term.clone()
                    }
                }
            }
            KernelTermNode::If { arguments } => {
                let guard = rewrite_guard(&arguments[0], from_root, to_root, &rewrite_leaf)?;
                // A guard the rewrite changed selects its arm as lowering
                // does for the written conditional: rewriting `flag(x)` by
                // `flag(x) == 1` in `if flag(x) == 1 { a } else { 0 }` gives
                // `a`, not `if true { a } else { 0 }`. A guard lowering
                // retains, such as a closed literal comparison, keeps both.
                let arm = (guard != arguments[0])
                    .then(|| StoredConditionTerm::from_root(guard.clone()))
                    .flatten()
                    .and_then(|guard| crate::kernel::spec::logical_spec_if_arm(&guard));
                match arm {
                    Some(truth) => values[&arguments[if truth { 1 } else { 2 }].id()].clone(),
                    None => KernelTerm::machine_if_shared(
                        ty,
                        [
                            guard,
                            values[&arguments[1].id()].clone(),
                            values[&arguments[2].id()].clone(),
                        ],
                    ),
                }
            }
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            } => binary(
                *format,
                *operator,
                values[&arguments[0].id()].clone(),
                values[&arguments[1].id()].clone(),
            ),
            KernelTermNode::MachineUnary {
                format,
                operator,
                operand,
            } => unary(*format, *operator, values[&operand.id()].clone()),
            KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => cast(
                *encoding,
                *source,
                *destination,
                values[&operand.id()].clone(),
            ),
            // A retained written call leaf is rewritten as a call: imported as
            // its shared call, as a rewritten call leaf is rebuilt, and walked
            // here. An unchanged call keeps the retained leaf.
            KernelTermNode::WrittenMachine(_) | KernelTermNode::MachineObservationInput { .. }
                if let Some(OldMachineTerm::ClickFunctionApplication {
                    name,
                    arguments,
                    declared,
                }) = term.retained_machine_input() =>
            {
                let call = KernelTermImport::default().machine_call(
                    ty,
                    &SharedPureApplication::intern_carried(
                        name.clone(),
                        arguments.clone(),
                        declared.clone(),
                    ),
                );
                let leaf: &dyn Fn(&OldMachineTerm, T) -> OldMachineTerm = &rewrite_leaf;
                let rewritten = rewrite(&call, from_root, to_root, leaf)?;
                if rewritten == call {
                    term.clone()
                } else {
                    rewritten
                }
            }
            KernelTermNode::MachineLiteral(_) if shared_compound => term.clone(),
            KernelTermNode::Variable(variable)
                if shared_compound && !crate::kernel::is_load_variable(variable) =>
            {
                term.clone()
            }
            _ => {
                let mut is_source = |root: &KernelTerm| {
                    let ty = format(root);
                    sources
                        .entry(ty)
                        .or_insert_with(|| source_root(ty, from))
                        .as_ref()
                        .is_some_and(|source| index_matches_source(root, source))
                };
                match leaf_route(term, from, &mut is_source) {
                    LeafRoute::Unchanged => term.clone(),
                    LeafRoute::Native(kind) => {
                        let _conversion =
                            crate::omt_census::enter_if(kind.is_some(), kind.unwrap_or_default());
                        rewrite_retained_leaf(term, &rewrite_leaf)?
                    }
                }
            }
        }
        .with_machine_observation_type(ty);
        if let Some(key) = cache_key {
            REWRITTEN.with(|cache| cache.borrow_mut().insert(key, value.clone()));
        }
        values.insert(term.id(), value);
    }
    values.remove(&root.id())
}

/// Reserved load-variable IDs are structural. Ordinary variables can never
/// acquire a load origin, so their rewrites may survive registry/fact changes.
/// Conversion payloads and load variables retain a query-local traversal.
fn static_syntax(root: &KernelTerm) -> Option<bool> {
    STATIC.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let nodes = children(term);
            if !finish && !nodes.is_empty() {
                pending.push((term, true));
                pending.extend(nodes.into_iter().map(|child| (child, false)));
                continue;
            }
            let value = match term.node() {
                KernelTermNode::Variable(variable) => !crate::kernel::is_load_variable(variable),
                KernelTermNode::MachineLiteral(_) => true,
                KernelTermNode::If { .. }
                | KernelTermNode::IntegerToMachine { .. }
                | KernelTermNode::BoolCast { .. }
                | KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::ApplicationCount(_)
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => false,
                _ => nodes.iter().all(|node| cache[&node.id()]),
            };
            cache.insert(term.id(), value);
        }
        Some(cache[&root.id()])
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int32_variable(id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id))
    }

    /// `x0 + x1 + ... + x(n-1)` over fresh variables from `base`.
    pub(super) fn variable_sum(base: u64, count: u64) -> KernelTerm {
        (1..count).fold(int32_variable(base), |sum, i| {
            KernelTerm::machine_binary_shared(T::Int32, O::Add, [sum, int32_variable(base + i)])
        })
    }

    /// A 4-byte read at `base[index]`.
    fn scaled_read(base: u64, index: OldMachineTerm) -> OldMachineTerm {
        KernelTermExport::machine(&read_root_at(
            base,
            crate::kernel::AddressOffset::scaled_int32_node(index, 4),
        ))
        .unwrap()
    }

    fn read_root_at(base: u64, offset: crate::kernel::AddressOffset) -> KernelTerm {
        let address = crate::kernel::Address::symbolic(Variable(base)).with_offset(offset);
        let point = crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new(),
        ));
        KernelTerm::shared_scalar_read_descriptor(
            T::Int32,
            &point,
            address.shared(),
            crate::kernel::LoadKind::Int32,
        )
    }

    /// A leaf whose roots do not mention the source is unchanged without
    /// writing the source or its replacement.
    #[test]
    fn unrelated_leaves_are_unchanged_without_exporting_the_equality() {
        let _session = VerificationSession::enter();
        let root = variable_sum(996_100, 4);
        let [from, to] = [int32_variable(996_200), int32_variable(996_201)];
        let leaf = super::super::written_leaf_rewrite(&from, &to);
        let conversions = crate::omt_census::conversion_count();
        let result = rewrite(&root, &from, &to, &leaf).unwrap();
        assert_eq!(result, root);
        assert_eq!(crate::omt_census::conversion_count(), conversions);
    }

    /// A read whose address index is the source is rewritten as natively;
    /// one whose index is unrelated is kept.
    #[test]
    fn reads_are_rewritten_exactly_when_their_index_names_the_source() {
        let _session = VerificationSession::enter();
        let [index, other, replacement] =
            [996_300, 996_301, 996_302].map(|id| OldMachineTerm::var(Variable(id)));
        let native = scaled_read(996_310, index.clone());
        let root = imported(T::Int32, &native);
        for (from, changes) in [(&index, true), (&other, false)] {
            let expected = super::super::rewrite_term(&native, from, &replacement);
            assert_eq!(expected != native, changes);
            let from_root = crate::kernel::proof::term_rewrite::written_source_root(from);
            let replacement_replacement =
                crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
            let result = rewrite(
                &root,
                &from_root,
                &replacement_replacement,
                |leaf, format| super::super::rewrite_term_at(leaf, format, from, &replacement),
            )
            .unwrap();
            assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
            if !changes {
                assert_eq!(result, root);
            }
        }
    }

    /// A call in a read's index observed at another type than the written
    /// call declares imports as its shared call root, and the read is
    /// rewritten as the native rewrite rewrites it
    /// (`string_get_size.click`'s `rewrite(tmp_len(j), 2u64)`).
    #[test]
    fn a_read_indexed_by_the_source_call_is_rewritten() {
        let _session = VerificationSession::enter();
        let argument = Variable(996_500);
        let index = KernelTerm::declared_call(
            KernelType::Program(ProgramType::Int64),
            "tmp_len".into(),
            vec![int32_variable(argument.0)],
            KernelType::Program(ProgramType::UInt64),
        );
        let root = read_root_at(
            996_510,
            crate::kernel::AddressOffset::int64_scaled(
                SharedMachineIntegerTerm::from_shared(T::Int64, index).unwrap(),
                1,
                true,
            ),
        );
        let call = OldMachineTerm::ClickFunctionApplication {
            name: "tmp_len".into(),
            arguments: vec![crate::kernel::PureFunctionArgument::SharedMachine(
                SharedMachineIntegerTerm::intern(T::Int32, OldMachineTerm::var(argument)),
            )],
            declared: crate::kernel::DeclaredResultType::declared(KernelType::Program(
                ProgramType::UInt64,
            )),
        };
        assert!(imported_source(T::Int64, &call).is_some());
        let native = KernelTermExport::machine(&root).unwrap();
        let replacement = OldMachineTerm::uint64_constant(2);
        let expected = super::super::rewrite_term(&native, &call, &replacement);
        assert_ne!(expected, native);
        let call_root = crate::kernel::proof::term_rewrite::written_source_root(&call);
        let replacement_replacement =
            crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
        let result = rewrite(
            &root,
            &call_root,
            &replacement_replacement,
            |leaf, format| super::super::rewrite_term_at(leaf, format, &call, &replacement),
        )
        .unwrap();
        assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
    }

    fn imported_source(format: T, term: &OldMachineTerm) -> Option<KernelTerm> {
        KernelTermImport::default().machine_arithmetic(format, term)
    }

    /// The literal route is fixed by shape: a 64-bit literal under a cited
    /// 32-bit constant keeps the native widening recovery; any other literal
    /// is unchanged.
    #[test]
    fn literal_leaves_route_by_shape() {
        let _session = VerificationSession::enter();
        let wide = KernelTerm::machine_word(T::Int64, 7);
        let narrow = KernelTerm::machine_word(T::Int32, 7);
        let variable = int32_variable(996_400);
        let mut never = |_: &KernelTerm| false;
        assert_eq!(
            leaf_route(&wide, MachineOperandView::Shared(&narrow), &mut never),
            LeafRoute::Native(Some("rewrite_leaf_widening"))
        );
        assert_eq!(
            leaf_route(&wide, MachineOperandView::Shared(&variable), &mut never),
            LeafRoute::Unchanged
        );
        assert_eq!(
            leaf_route(&narrow, MachineOperandView::Shared(&narrow), &mut never),
            LeafRoute::Unchanged
        );
    }

    #[test]
    fn retained_float_conversion_exact_rewrite_matches_native() {
        let _session = VerificationSession::enter();
        let from = OldMachineTerm::var(Variable(995889));
        let to = OldMachineTerm::constant(0x3fc00000);
        let native = OldMachineTerm::opaque_conversion("c_float32_to_int32", from.clone());
        let expected = super::super::rewrite_term(&native, &from, &to);
        assert_ne!(expected, native);
        for format in crate::kernel::machine_integer::FORMATS {
            let root = imported(format, &native);
            let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
            let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
            let result = rewrite(&root, &from_root, &to_replacement, |leaf, format| {
                super::super::rewrite_term_at(leaf, format, &from, &to)
            })
            .expect("retained conversion rewrite");
            assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
            let (canonical, _) = canonical(&root).expect("conversion canonicalization");
            assert_eq!(
                KernelTermExport::machine(&canonical[&root.id()]).unwrap(),
                native
            );
        }
    }

    #[test]
    fn common_call_exact_rewriting_preserves_common_results_and_noops() {
        use crate::kernel::{PureFunctionArgument, SharedPureApplication};
        let _session = VerificationSession::enter();
        let from = OldMachineTerm::var(Variable(995880));
        let to = OldMachineTerm::var(Variable(995881));
        let missing = OldMachineTerm::var(Variable(995882));
        for format in crate::kernel::machine_integer::FORMATS {
            let application = SharedPureApplication::intern_declared(
                "exact_call".into(),
                vec![PureFunctionArgument::Value(crate::kernel::int32(
                    from.clone(),
                ))],
                crate::kernel::DeclaredResultType::int32(),
            );
            let root = KernelTermImport::default().machine_call(format, &application);
            let native = KernelTermExport::machine(&root).unwrap();
            let expected = super::super::rewrite_term(&native, &from, &to);
            let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
            let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
            let exports = KernelTermExport::machine_export_count();
            let result = rewrite(&root, &from_root, &to_replacement, |leaf, format| {
                super::super::rewrite_term_at(leaf, format, &from, &to)
            })
            .unwrap();
            assert!(matches!(result.node(), KernelTermNode::Call { .. }));
            let missing_root = crate::kernel::proof::term_rewrite::written_source_root(&missing);
            let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
            let noop = rewrite(&root, &missing_root, &to_replacement, |leaf, format| {
                super::super::rewrite_term_at(leaf, format, &missing, &to)
            })
            .unwrap();
            assert_eq!(noop, root);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
        }
    }

    #[test]
    fn opaque_replacements_and_retained_leaves_match_native_without_export() {
        let _session = VerificationSession::enter();
        for ty in [T::Int32, T::UInt64] {
            let x = OldMachineTerm::var(Variable(1006400));
            let opaque = OldMachineTerm::If {
                condition: crate::kernel::StoredConditionTerm::variable(Variable(1006401)),
                then_term: x.clone().into(),
                else_term: OldMachineTerm::var(Variable(1006402)).into(),
            };
            let sum = OldMachineTerm::written_binary(ty, O::Add, x.clone(), x.clone());
            for native in [sum.clone(), opaque.clone()] {
                let root = retained(ty, &native);
                for from in [
                    x.clone(),
                    sum.clone(),
                    OldMachineTerm::var(Variable(1006403)),
                ] {
                    let expected = super::super::rewrite_term_at(&native, ty, &from, &opaque);
                    let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
                    let opaque_replacement =
                        crate::kernel::proof::term_rewrite::written_replacement_root(&opaque);
                    let exports = KernelTermExport::machine_export_count();
                    let result = rewrite(&root, &from_root, &opaque_replacement, |leaf, format| {
                        super::super::rewrite_term_at(leaf, format, &from, &opaque)
                    })
                    .unwrap();
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    if expected == native {
                        assert_eq!(result, root, "missing sources must retain identity");
                    }
                    assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
                }
            }
        }
    }

    #[test]
    fn opaque_exact_sources_and_replacements_retain_both_fold_endpoint_formats() {
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1006410));
        let to = OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(1006411)),
            then_term: x.clone().into(),
            else_term: OldMachineTerm::var(Variable(1006412)).into(),
        };
        for (x, to) in [(x.clone(), to.clone()), (to, x)] {
            for ty in [T::Int32, T::UInt64] {
                let native = OldMachineTerm::written_binary(ty, O::Add, x.clone(), x.clone());
                let start = SharedIntegerRangeEndpoint::intern(x.clone())
                    .with_shared_operand(
                        retained(ty, &native).with_machine_observation_type(T::Int32),
                    )
                    .unwrap();
                let end =
                    SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(Variable(1006413)));
                let body: SharedIntegerTerm = IntegerTerm::Variable(Variable(1006414)).into();
                let fold = IntegerTerm::RangeFold {
                    index: if ty == T::Int32 {
                        IntegerRangeFoldIndex::Int32 { start, end }
                    } else {
                        IntegerRangeFoldIndex::UInt64 { start, end }
                    },
                    initial: IntegerTerm::constant_i64(0).into(),
                    accumulator: Variable(1006414),
                    item: Variable(1006415),
                    body: body.clone(),
                };
                let goal = Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::Equal
                        .condition(fold, IntegerTerm::constant_i64(0)),
                    true,
                );
                let equality = Proposition::condition_is(
                    StoredConditionTerm::int32_equal(x.clone(), to.clone()),
                    true,
                );
                let exports = KernelTermExport::machine_export_count();
                let result =
                    super::super::rewrite_with_admitted_equality_as_written(&goal, &equality)
                        .unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) =
                    &result.written_integer_comparison()
                else {
                    panic!("integer equality")
                };
                let IntegerTerm::RangeFold {
                    index,
                    body: actual_body,
                    ..
                } = left.as_ref()
                else {
                    panic!("fold")
                };
                assert_eq!(actual_body, &body);
                let (IntegerRangeFoldIndex::Int32 { start, .. }
                | IntegerRangeFoldIndex::UInt64 { start, .. }) = index
                else {
                    panic!("machine endpoints")
                };
                assert!(start.machine_operand().shared_operand().is_some());
                assert_eq!(start.value(), &super::super::rewrite_term(&native, &x, &to));
            }
        }
    }

    #[test]
    fn opaque_compound_sources_match_without_export() {
        let _session = VerificationSession::enter();
        let opaque = OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(1006420)),
            then_term: OldMachineTerm::var(Variable(1006421)).into(),
            else_term: OldMachineTerm::var(Variable(1006422)).into(),
        };
        let source = OldMachineTerm::add(opaque.clone(), opaque);
        let replacement = OldMachineTerm::constant(7);
        let root = retained(T::Int32, &source);
        let input =
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(T::Int32, root).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let source_root = retained(T::Int32, &source);
        let replacement_replacement =
            crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
            &source_root,
            &replacement_replacement,
        );
        assert_eq!(rewrite.integer(&input), IntegerTerm::constant_i64(7));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(rewrite.refusal().is_none());
        drop(rewrite);
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(input, IntegerTerm::constant_i64(0)),
            true,
        );
        let equality =
            Proposition::condition_is(StoredConditionTerm::int32_equal(source, replacement), true);
        assert_eq!(
            super::super::rewrite_with_admitted_equality_as_written(&goal, &equality).unwrap(),
            Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal.written(
                    IntegerTerm::constant_i64(7).into(),
                    IntegerTerm::constant_i64(0).into()
                ),
                true
            ),
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn opaque_sources_match_canonical_reads_without_export() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new().with_block("opaque-canonical", 16));
        let pointer = SymbolicMemory::global_pointer("opaque-canonical");
        let later = intern_memory(memory.memory().clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_variable_value(1006433),
        ));
        let sum = |memory: SharedMemory, literal| {
            OldMachineTerm::written_binary(
                T::Int32,
                O::Add,
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(1006430)),
                    then_term: OldMachineTerm::read_named(
                        ProgramPoint::at(&memory),
                        pointer.clone(),
                        LoadKind::Int32,
                    )
                    .into(),
                    else_term: OldMachineTerm::var(Variable(1006431)).into(),
                },
                literal,
            )
        };
        let native = sum(memory.clone(), OldMachineTerm::constant(1));
        let root = retained(T::Int32, &native);
        let to = OldMachineTerm::var(Variable(1006432));
        for (retained_state, hit) in [(memory, true), (later, false)] {
            let source = sum(retained_state, OldMachineTerm::uint32_constant(1));
            assert_ne!(native, source);
            let expected = super::super::rewrite_term(&native, &source, &to);
            assert_eq!(expected, if hit { to.clone() } else { native.clone() });
            let retained_source = retained(T::Int32, &source);
            let retained_to = retained(T::Int32, &to);
            {
                let from = &retained_source;
                {
                    let replacement = &retained_to;
                    let exports = KernelTermExport::machine_export_count();
                    let result = rewrite(&root, from, replacement, |leaf, format| {
                        super::super::rewrite_term_at(leaf, format, &source, &to)
                    })
                    .unwrap();
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
                }
            }
        }
    }

    #[test]
    fn opaque_address_sources_keep_the_native_mask_matching_rule() {
        let _session = VerificationSession::enter();
        let pointer = Address::symbolic(Variable(1006440));
        let plain = OldMachineTerm::integer_address(pointer.clone());
        let annotated = OldMachineTerm::object_pointer_address(
            pointer,
            Some(crate::kernel::effective_type::CAccessClass::Struct(
                crate::kernel::effective_type::CStructClass::opaque("source-node"),
            )),
        );
        let mask =
            |left, right| OldMachineTerm::written_binary(T::UInt64, O::BitwiseAnd, left, right);
        let from = mask(plain, OldMachineTerm::uint64_constant(7));
        let to = OldMachineTerm::var(Variable(1006441));
        for native in [
            mask(annotated.clone(), OldMachineTerm::uint64_constant(7)),
            mask(OldMachineTerm::uint64_constant(7), annotated),
        ] {
            assert_eq!(super::super::rewrite_term(&native, &from, &to), to);
            let root = retained(T::UInt64, &native);
            let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
            let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
            let exports = KernelTermExport::machine_export_count();
            let result = rewrite(&root, &from_root, &to_replacement, |leaf, format| {
                super::super::rewrite_term_at(leaf, format, &from, &to)
            })
            .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelTermExport::machine(&result).unwrap(), to);
        }
    }

    fn differential(format: T) {
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1006000));
        let y = OldMachineTerm::var(Variable(1006001));
        let c = |bits| KernelTermExport::machine(&constant(format, bits)).unwrap();
        let raw = |op, a, b| OldMachineTerm::written_binary(format, op, a, b);
        let pairs = [
            (x.clone(), y.clone()),
            (x.clone(), c(0)),
            (c(1), x.clone()),
            (c(7), c(3)),
            (x.clone(), x.clone()),
            (c(u64::MAX), x.clone()),
            (raw(O::Add, x.clone(), c(7)), c(7)),
            (raw(O::Subtract, x.clone(), c(7)), c(7)),
            (raw(O::BitwiseAnd, x.clone(), c(3)), c(1)),
            (raw(O::BitwiseOr, x.clone(), c(3)), c(1)),
        ];
        for op in [
            O::Add,
            O::Subtract,
            O::Multiply,
            O::Divide,
            O::Remainder,
            O::BitwiseAnd,
            O::BitwiseOr,
            O::BitwiseXor,
            O::ShiftLeft,
            O::ShiftRight,
        ] {
            if format.format().bits() < 32
                && !crate::kernel::primitives::is_native_narrow_operator(op)
            {
                continue;
            }
            for (a, b) in &pairs {
                let native = raw(op, a.clone(), b.clone());
                let root = imported(format, &native);
                for to in [y.clone(), c(0), c(1), c(u64::MAX)] {
                    let expected = super::super::rewrite_term(&native, &x, &to);
                    let x_root = crate::kernel::proof::term_rewrite::written_source_root(&x);
                    let to_replacement =
                        crate::kernel::proof::term_rewrite::written_replacement_root(&to);
                    let exports = KernelTermExport::machine_export_count();
                    let found = rewrite(&root, &x_root, &to_replacement, |leaf, format| {
                        super::super::rewrite_term_at(leaf, format, &x, &to)
                    })
                    .expect("shared result");
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(
                        KernelTermExport::machine(&found).unwrap(),
                        expected,
                        "{format:?} {op:?}: {native:?} -> {to:?}"
                    );
                }
            }
        }
    }
    #[test]
    fn word32_rewrites_keep_the_original_mixed_width_shift_count() {
        let _session = VerificationSession::enter();
        for format in [T::Int32, T::UInt32] {
            let value = KernelTerm::machine_word(format, 7);
            for count_format in [T::Int8, T::UInt64, T::UInt128] {
                let count = KernelTerm::variable(
                    KernelType::Program(count_format.program_type()),
                    Variable(995891),
                );
                for op in [O::ShiftLeft, O::ShiftRight] {
                    for result in [
                        binary(format, op, value.clone(), count.clone()),
                        transport_binary(format, op, value.clone(), count.clone()),
                    ] {
                        let KernelTermNode::MachineBinary { arguments, .. } = result.node() else {
                            panic!("shift by a symbolic count");
                        };
                        assert_eq!(arguments[1], count);
                    }
                }
            }
        }
    }

    #[test]
    fn exact_and_framed_wide_rewrites_keep_independent_literal_count_types() {
        let _session = VerificationSession::enter();
        for format in [T::Int64, T::UInt64] {
            for (left_bits, count_format, count_bits) in [
                (1, T::UInt32, 63),
                (u128::from(i64::MAX as u64), T::Int32, 1),
                (u128::from(i64::MIN as u64), T::UInt32, 2),
                (7, T::UInt16, 9),
                (7, T::UInt128, 1 << 90),
                (7, T::Int32, u128::from(u32::MAX)),
            ] {
                let left = KernelTerm::machine_word(format, left_bits);
                let right = KernelTerm::machine_word(count_format, count_bits);
                for op in [O::ShiftLeft, O::ShiftRight] {
                    let expected = OldMachineTerm::machine_binary(
                        format,
                        op,
                        left.machine_literal().unwrap().old_term(),
                        right.machine_literal().unwrap().old_term(),
                    );
                    let exports = KernelTermExport::machine_export_count();
                    let results = [
                        binary(format, op, left.clone(), right.clone()),
                        transport_binary(format, op, left.clone(), right.clone()),
                    ];
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    for result in results {
                        assert_eq!(KernelTermExport::machine(&result).unwrap(), expected);
                        if let KernelTermNode::MachineBinary { arguments, .. } = result.node() {
                            assert_eq!(arguments[1].ty(), right.ty());
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn replay_legacy_cast_literals_preserves_signedness_and_written_low_word() {
        use MachineCastSpelling as S;

        let _session = VerificationSession::enter();
        for (encoding, written, bits, expected) in [
            (
                S::Int64From32,
                T::UInt32,
                u128::from(u32::MAX),
                (T::Int64, u128::from(u64::MAX)),
            ),
            (
                S::Int64FromUInt32,
                T::Int32,
                u128::from(u32::MAX),
                (T::Int64, u128::from(u32::MAX)),
            ),
            (
                S::UInt64From32,
                T::UInt32,
                u128::from(u32::MAX),
                (T::UInt64, u128::from(u32::MAX)),
            ),
            (
                S::UInt64FromInt32,
                T::Int32,
                u128::from(u32::MAX),
                (T::UInt64, u128::from(u64::MAX)),
            ),
            (
                S::UInt64FromInt64,
                T::Int64,
                u128::from(u64::MAX),
                (T::UInt64, u128::from(u64::MAX)),
            ),
            (S::UInt32From64, T::UInt64, (1 << 63) | 7, (T::Int32, 7)),
            (S::UInt32From64, T::Int64, (1 << 63) | 9, (T::Int32, 9)),
        ] {
            let (source, destination) = encoding.legacy_formats().unwrap();
            let operand = KernelTerm::machine_word(written, bits);
            let original =
                KernelTerm::machine_cast_shared(encoding, source, destination, operand.clone());
            let transported = transport_node(&original, std::slice::from_ref(&operand)).unwrap();
            let result = cast(encoding, source, destination, operand);
            assert_eq!(transported, result);
            assert_eq!(
                result.ty(),
                &KernelType::Program(destination.program_type())
            );
            assert_eq!(
                MachineOperandView::Shared(&result).written_literal_bits(),
                Some(expected),
                "{encoding:?}"
            );
        }
    }

    #[test]
    fn a_recovered_literal_widening_reads_its_replacement_at_its_own_type() {
        let _session = VerificationSession::enter();
        // In a 64-bit equality goal, `rewrite(0, side)` with an `int32`
        // side over a `0u64` recovers
        // the `uint32` widening of the cited constant and writes the
        // replacement's conversion to `uint32`: `side as uint32 as uint64`.
        let side = KernelTerm::variable(
            KernelType::Program(T::Int32.program_type()),
            Variable(1_009_310),
        );
        let zero = KernelTerm::machine_word(T::Int32, 0);
        let wide_zero = KernelTerm::machine_word(T::UInt64, 0);
        let leaf = super::super::written_leaf_rewrite_for(&zero, &side, true);
        let rewritten = rewrite(&wide_zero, &zero, &side, &leaf).expect("rewritten literal");
        let KernelTermNode::MachineCast {
            source, operand, ..
        } = rewritten.node()
        else {
            panic!("{:?}", rewritten.node());
        };
        assert_eq!(*source, T::UInt32);
        assert_eq!(operand.ty(), &KernelType::Program(T::UInt32.program_type()));
        assert!(
            matches!(
                operand.node(),
                KernelTermNode::MachineCast {
                    source: T::Int32,
                    ..
                }
            ),
            "{:?}",
            operand.node()
        );
    }

    #[test]
    fn exact_rewrite_shared_casts_unaries_and_literal_recovery_match_native() {
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1006100));
        let y = OldMachineTerm::var(Variable(1006101));
        let mut terms = Vec::new();
        for ty in [T::Int8, T::UInt16, T::Int32, T::UInt32, T::Int64, T::UInt64] {
            let zero = KernelTermExport::machine(&constant(ty, 0)).unwrap();
            terms.push((
                ty,
                OldMachineTerm::written_unary(ty, MachineUnaryOp::BitwiseNot, x.clone()),
                zero.clone(),
            ));
            for destination in [T::Int8, T::UInt16, T::Int32, T::UInt32, T::Int64, T::UInt64] {
                terms.push((
                    destination,
                    OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        from: ty,
                        to: destination,
                        value: Box::new(x.clone()),
                    },
                    zero.clone(),
                ));
            }
        }
        for encoding in [
            MachineCastSpelling::Int64From32,
            MachineCastSpelling::UInt64From32,
            MachineCastSpelling::UInt32From64,
            MachineCastSpelling::Int64FromUInt32,
            MachineCastSpelling::UInt64FromInt32,
            MachineCastSpelling::UInt64FromInt64,
        ] {
            let (source, destination) = encoding.legacy_formats().unwrap();
            let zero = KernelTermExport::machine(&constant(source, 0)).unwrap();
            terms.push((
                destination,
                OldMachineTerm::legacy_cast(encoding, Box::new(x.clone())),
                zero.clone(),
            ));
            for operand in [
                OldMachineTerm::written_binary(source, O::Add, x.clone(), zero.clone()),
                OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: T::Int32,
                    to: source,
                    value: Box::new(x.clone()),
                },
            ] {
                terms.push((
                    destination,
                    OldMachineTerm::legacy_cast(encoding, Box::new(operand)),
                    zero.clone(),
                ));
            }
        }
        for (ty, native, zero) in terms {
            for to in [zero, y.clone()] {
                let root = imported(ty, &native);
                let expected = super::super::rewrite_term(&native, &x, &to);
                let x_root = crate::kernel::proof::term_rewrite::written_source_root(&x);
                let to_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&to);
                let exports = KernelTermExport::machine_export_count();
                let found = rewrite(&root, &x_root, &to_replacement, |leaf, format| {
                    super::super::rewrite_term_at(leaf, format, &x, &to)
                })
                .unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    KernelTermExport::machine(&found).unwrap(),
                    expected,
                    "{native:?} -> {to:?}"
                );
            }
        }
        for (ty, native) in [
            (T::Int64, OldMachineTerm::int64_constant(-1)),
            (T::UInt64, OldMachineTerm::uint64_constant(u64::MAX)),
            (
                T::UInt64,
                OldMachineTerm::uint64_constant(u64::from(u32::MAX)),
            ),
        ] {
            let from = OldMachineTerm::constant(u32::MAX);
            let root = imported(ty, &native);
            let expected = super::super::rewrite_term(&native, &from, &y);
            let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
            let y_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&y);
            let found = rewrite(&root, &from_root, &y_replacement, |leaf, format| {
                super::super::rewrite_term_at(leaf, format, &from, &y)
            })
            .unwrap();
            assert_eq!(KernelTermExport::machine(&found).unwrap(), expected);
        }
    }

    #[test]
    fn conditional_rewrite_checks_guard_dependencies_without_caching_a_boolean_cast() {
        let _session = VerificationSession::enter();
        let guard = KernelTerm::variable(KernelType::Bool, Variable(1006220));
        let cast = KernelTerm::bool_cast(T::UInt8, guard.clone()).unwrap();
        let from = OldMachineTerm::var(Variable(1006221));
        let to = OldMachineTerm::var(Variable(1006222));
        let other = KernelTerm::int32_literal(7);
        let choice = KernelTerm::machine_if_shared(
            T::Int32,
            [guard.clone(), imported(T::Int32, &from), other.clone()],
        );
        let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
        let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
        let result = rewrite(&choice, &from_root, &to_replacement, |leaf, format| {
            super::super::rewrite_term_at(leaf, format, &from, &to)
        })
        .unwrap();
        let KernelTermNode::If { arguments } = result.node() else {
            panic!("expected the rewritten choice");
        };
        assert_eq!(arguments, &[guard, imported(T::Int32, &to), other]);
        assert!(!cast.has_cached_machine_leaf());
    }

    #[test]
    fn a_comparison_guard_is_rewritten_by_the_shared_walker_without_a_written_leaf() {
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1006260));
        let y = OldMachineTerm::var(Variable(1006261));
        let word = |v: &OldMachineTerm| imported(T::Int32, v);
        let zero = word(&OldMachineTerm::constant(0));
        let guard = KernelTerm::boolean_comparison_raw(
            T::Int32,
            CompareRelation::Equal,
            [word(&x), zero.clone()],
        );
        let written = OldMachineTerm::BoolCast {
            to: T::UInt8,
            value: crate::kernel::StoredConditionTerm::from_root(guard.clone()).unwrap(),
        };
        let expected = KernelTermImport::default()
            .truth_of_bool_word(&super::super::rewrite_term(&written, &x, &y));
        let x_root = crate::kernel::proof::term_rewrite::written_source_root(&x);
        let y_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&y);
        let found = rewrite_guard(&guard, &x_root, &y_replacement, &|_, _| {
            panic!("a guard that is not the whole source needs no written leaf")
        });
        assert_eq!(found, Some(expected));
        let unrelated =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1006262));
        assert_eq!(
            rewrite_guard(&guard, &unrelated, &y_replacement, &|_, _| unreachable!()),
            Some(guard.clone())
        );
    }

    #[test]
    fn a_retained_written_call_leaf_is_rewritten_as_a_call_without_a_written_leaf() {
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1006270));
        let y = OldMachineTerm::var(Variable(1006271));
        let native = OldMachineTerm::ClickFunctionApplication {
            name: "call_leaf".into(),
            arguments: vec![crate::kernel::PureFunctionArgument::Value(
                crate::kernel::int32(x.clone()),
            )],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let root = KernelTerm::written_machine_operand(T::Int32, &native);
        assert!(matches!(root.node(), KernelTermNode::WrittenMachine(_)));
        let expected = super::super::rewrite_term(&native, &x, &y);
        let x_root = crate::kernel::proof::term_rewrite::written_source_root(&x);
        let y_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&y);
        let found = rewrite(&root, &x_root, &y_replacement, |_, _| {
            panic!("a retained call leaf needs no written leaf")
        })
        .unwrap();
        assert_eq!(KernelTermExport::machine(&found).unwrap(), expected);
        let unrelated = OldMachineTerm::var(Variable(1006272));
        let unrelated_root = crate::kernel::proof::term_rewrite::written_source_root(&unrelated);
        let y_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&y);
        assert_eq!(
            rewrite(
                &root,
                &unrelated_root,
                &y_replacement,
                |_, _| unreachable!()
            ),
            Some(root.clone())
        );
    }

    #[test]
    fn exact_rewrite_selects_a_retained_boolean_cast_guard() {
        let _session = VerificationSession::enter();
        let from_guard = KernelTerm::variable(KernelType::Bool, Variable(1006240));
        let to_guard = KernelTerm::variable(KernelType::Bool, Variable(1006241));
        let from = KernelTerm::bool_cast(T::UInt8, from_guard.clone()).unwrap();
        let to = KernelTerm::bool_cast(T::UInt64, to_guard.clone()).unwrap();
        let yes = KernelTerm::int32_literal(7);
        let no = KernelTerm::int32_literal(9);
        let choice = KernelTerm::machine_if_shared(T::Int32, [from_guard, yes.clone(), no.clone()]);
        let rewritten = rewrite(&choice, &from, &to, |_, _| {
            panic!("a retained whole-guard rewrite needs no written leaf")
        })
        .unwrap();
        let KernelTermNode::If { arguments } = rewritten.node() else {
            panic!("expected the rewritten choice");
        };
        assert_eq!(arguments, &[to_guard, yes, no]);
        assert!(!from.has_cached_machine_leaf());
        assert!(!to.has_cached_machine_leaf());
    }

    #[test]
    fn exact_rewrite_of_a_retained_call_guard_keeps_both_machine_arms() {
        let _session = VerificationSession::enter();
        let guard = KernelTerm::fixture_call(
            KernelType::Bool,
            "step24_guard".into(),
            vec![KernelTerm::int32_literal(7)],
        );
        let next = KernelTerm::variable(KernelType::Bool, Variable(1_009_150));
        let from = KernelTerm::bool_cast(T::UInt8, guard.clone()).unwrap();
        let to = KernelTerm::bool_cast(T::Int32, next.clone()).unwrap();
        let yes = KernelTerm::int32_literal(4);
        let no = KernelTerm::int32_literal(9);
        let input =
            KernelTerm::machine_if_shared(T::Int32, [guard.clone(), yes.clone(), no.clone()]);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            rewrite_guard(&guard, &from, &to, &|_, _| {
                panic!("exact retained guard requires no written leaf")
            }),
            Some(next.clone())
        );
        assert!(!from.has_cached_machine_leaf());
        assert!(!to.has_cached_machine_leaf());
        assert!(!guard.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let rewritten = rewrite(&input, &from, &to, |leaf, _| {
            // The ordinary branch walk can still inspect literal leaves.
            assert!(leaf.bool_cast_operand().is_none());
            leaf.clone()
        })
        .unwrap();
        let KernelTermNode::If { arguments } = rewritten.node() else {
            panic!("expected the rewritten choice");
        };
        assert_eq!(arguments, &[next, yes, no]);
    }

    #[test]
    fn exact_rewrite_of_a_call_guard_matches_its_whole_word_before_arguments() {
        let _session = VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1006201));
        let y = OldMachineTerm::var(Variable(1006202));
        let word = |v: &OldMachineTerm| imported(T::Int32, v);
        let call =
            KernelTerm::fixture_call(KernelType::Bool, "guard_argument".into(), vec![word(&x)]);
        let input = KernelTerm::machine_if_shared(
            T::Int32,
            [
                call.clone(),
                word(&OldMachineTerm::constant(4)),
                word(&OldMachineTerm::constant(9)),
            ],
        );
        let cast = OldMachineTerm::BoolCast {
            to: T::UInt8,
            value: crate::kernel::StoredConditionTerm::from_root(call.clone()).unwrap(),
        };
        for (from, to) in [
            (&x, &y),
            (&cast, &OldMachineTerm::constant(0)),
            (&y, &x),
            (&cast, &cast),
        ] {
            let from_root = crate::kernel::proof::term_rewrite::written_source_root(from);
            let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(to);
            let result = rewrite(&input, &from_root, &to_replacement, |leaf, _| {
                assert!(
                    leaf.bool_cast_operand().is_none(),
                    "guard reached the written-leaf callback"
                );
                super::super::rewrite_term(leaf, from, to)
            })
            .unwrap();
            let KernelTermNode::If { arguments } = result.node() else {
                panic!("raw conditional")
            };
            let expected_word = super::super::rewrite_term(&cast, from, to);
            let expected = KernelTermImport::default().truth_of_bool_word(&expected_word);
            assert!(
                BooleanOperandView::Shared(&arguments[0])
                    .syntax_equal(BooleanOperandView::Shared(&expected))
            );
            if expected_word == cast {
                assert_eq!(arguments[0], call);
            }
        }
    }

    #[test]
    fn exact_rewrite_canonicalizes_held_reads_without_opening_words() {
        let _session = VerificationSession::enter();
        let pointer = SymbolicMemory::global_pointer("held-canonical-rewrite");
        let memory = SymbolicMemory::new()
            .with_block("global:held-canonical-rewrite", 16)
            .store(pointer.clone(), ProgramValue::uint64_literal(37));
        let point = crate::kernel::ProgramPoint::starting_at(&memory).for_exact_read();
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let read = crate::kernel::KernelMemoryRead::at(point, &pointer).written_read(kind);
        let root = KernelTerm::from_owned_machine_read(T::UInt64, read.clone());
        let exports = KernelTermExport::machine_export_count();

        let (values, loads) = canonical(&root).unwrap();
        assert!(loads[&root.id()]);
        assert!(
            matches!(
                root.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ) && !root.has_cached_machine_leaf()
        );
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let result = KernelTermExport::machine(&values[&root.id()]).unwrap();
        assert_eq!(result, OldMachineTerm::uint64_constant(37));
        crate::kernel::eval::clear_load_canonicalization_caches();
        crate::kernel::memory_history::clear_canonical_form_caches();
        assert_eq!(
            result,
            crate::kernel::eval::canonical_term(&read.into_word())
        );

        let unknown = Address::symbolic(Variable(896_512));
        let point =
            crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let read = crate::kernel::KernelMemoryRead::at(point, &unknown).written_read(kind);
        let root = KernelTerm::from_owned_machine_read(T::UInt64, read);
        let index = SharedMachineIntegerTerm::from_shared(T::UInt64, root.clone()).unwrap();
        let selected = canonical_index(&index).unwrap();
        assert_eq!(selected.shared_operand(), Some(&root));
        assert!(
            matches!(
                root.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ) && !root.has_cached_machine_leaf()
        );
        assert!(!root.has_cached_machine_leaf());
    }

    #[test]
    fn exact_rewrite_shared_reads_match_canonical_sources_and_retain_addresses() {
        let _session = VerificationSession::enter();
        let pointer = SymbolicMemory::global_pointer("shared-exact-load");
        let memory = intern_memory(SymbolicMemory::new().with_block("shared-exact-load", 16));
        let raw = OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let named = crate::kernel::eval::canonical_term(&raw);
        assert!(matches!(named, OldMachineTerm::MemoryLoad(..)));
        let add = |value| {
            OldMachineTerm::written_binary(
                T::Int32,
                O::Add,
                value,
                OldMachineTerm::uint32_constant(1),
            )
        };
        let native = add(named);
        let from = add(raw);
        let to = OldMachineTerm::constant(9);
        let root = imported(T::Int32, &native);
        let expected = super::super::rewrite_term(&native, &from, &to);
        assert_eq!(expected, to);
        let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
        let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
        let exports = KernelTermExport::machine_export_count();
        let found = rewrite(&root, &from_root, &to_replacement, |leaf, format| {
            super::super::rewrite_term_at(leaf, format, &from, &to)
        })
        .unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::machine(&found).unwrap(), expected);

        let index = OldMachineTerm::var(Variable(1006200));
        let indexed =
            pointer.offset_by_int32_elements(crate::kernel::MachineOperandView::Old(&index));
        let read = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &indexed,
            LoadKind::Int32,
        );
        let native = OldMachineTerm::var(read);
        let root = imported(T::Int32, &native);
        let one = OldMachineTerm::constant(1);
        let expected = super::super::rewrite_term(&native, &index, &one);
        assert_ne!(expected, native);
        let index_root = crate::kernel::proof::term_rewrite::written_source_root(&index);
        let one_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&one);
        let found = rewrite(&root, &index_root, &one_replacement, |leaf, format| {
            super::super::rewrite_term_at(leaf, format, &index, &one)
        })
        .unwrap();
        assert_eq!(found, imported(T::Int32, &expected));
        let descriptor = KernelTermExport::machine(&root).unwrap();
        crate::kernel::eval::clear_load_variable_registry();
        let expected = super::super::rewrite_term(&descriptor, &index, &one);
        assert_ne!(expected, descriptor);
        let index_root = crate::kernel::proof::term_rewrite::written_source_root(&index);
        let one_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&one);
        let found = rewrite(&root, &index_root, &one_replacement, |leaf, format| {
            super::super::rewrite_term_at(leaf, format, &index, &one)
        })
        .unwrap();
        assert_eq!(found, imported(T::Int32, &expected));
    }

    #[test]
    fn legacy_cast_rewrite_keeps_mixed_width_literal_spelling() {
        let _session = VerificationSession::enter();
        for encoding in [
            MachineCastSpelling::Int64From32,
            MachineCastSpelling::UInt64From32,
            MachineCastSpelling::Int64FromUInt32,
            MachineCastSpelling::UInt64FromInt32,
            MachineCastSpelling::UInt32From64,
            MachineCastSpelling::UInt64FromInt64,
        ] {
            let (source, destination) = encoding.legacy_formats().expect("legacy cast");
            for format in crate::kernel::machine_integer::FORMATS {
                let bits = format.format().mask();
                for bits in [0, 1, bits] {
                    let input = KernelTerm::machine_word(format, bits);
                    let value = KernelTermExport::machine(&input).expect("native literal");
                    let raw = OldMachineTerm::legacy_cast(encoding, Box::new(value));
                    let (operator, operand) = raw.as_unary().expect("native cast");
                    let expected = imported(destination, &operator.build(operand.clone()));
                    let count = KernelTermExport::machine_export_count();
                    assert_eq!(
                        cast(encoding, source, destination, input),
                        expected,
                        "{encoding:?} with {format:?} bits {bits:#x}",
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), count);
                }
            }
        }
    }

    #[test]
    fn canonical_literal_slots_match_native_peeling() {
        let _session = VerificationSession::enter();
        let inputs = [
            KernelTerm::int32_literal(u32::MAX),
            KernelTerm::machine_word(T::UInt32, u128::from(u32::MAX)),
            KernelTerm::machine_word(T::Int64, 1),
            KernelTerm::written_machine_literal(T::UInt32, u128::from(u32::MAX) + 1),
            KernelTerm::written_machine_literal(T::Int32, u128::from(u32::MAX) + 1),
        ];
        for operand in inputs {
            let native = literal(&operand).expect("native control");
            for format in [T::Int32, T::UInt32] {
                let expected = imported(format, &native.clone().constant_word32());
                assert_eq!(canonical_literal_operand(format, operand.clone()), expected);
                let unary = KernelTerm::machine_unary_shared(
                    format,
                    MachineUnaryOp::BitwiseNot,
                    operand.clone(),
                );
                let (nodes, _) = canonical(&unary).expect("canonical unary");
                assert_eq!(children(&nodes[&unary.id()]), [&expected]);
            }
            for encoding in [
                MachineCastSpelling::Int64From32,
                MachineCastSpelling::UInt64From32,
                MachineCastSpelling::Int64FromUInt32,
                MachineCastSpelling::UInt64FromInt32,
            ] {
                let (source, destination) = encoding.legacy_formats().expect("legacy cast");
                let expected = imported(source, &native.clone().constant_word32());
                let cast =
                    KernelTerm::machine_cast_shared(encoding, source, destination, operand.clone());
                let (nodes, _) = canonical(&cast).expect("canonical widening");
                assert_eq!(children(&nodes[&cast.id()]), [&expected]);
            }
        }
    }

    #[test]
    fn canonical_call_indices_keep_typed_producers_and_mixed_slots() {
        use crate::kernel::{AlgebraicBitvectorMatchArm, KernelMatch};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_011_608));
        let point =
            ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new())).for_exact_read();
        let read = OldMachineTerm::read_named(point, cell, LoadKind::Int32);
        let matched = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::constant(5),
            }],
        };
        let native = OldMachineTerm::PureFunctionApplication {
            name: "pure_index".into(),
            arguments: vec![read.clone(), matched.clone()],
        };
        let expected = crate::kernel::eval::canonical_term(&native);
        let [read, matched] = [&read, &matched].map(|word| imported(T::Int32, word));
        let word_call = KernelTerm::machine_word_call(
            T::Int32,
            "pure_index".into(),
            vec![read.clone(), matched.clone()],
        );
        let mixed = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "mixed_index".into(),
            vec![read, matched.clone(), KernelTerm::integer_literal(7.into())],
        );
        let exports = KernelTermExport::machine_export_count();
        let arms = KernelMatch::scalar_output_count();
        let word_index =
            SharedMachineIntegerTerm::from_shared(T::Int32, word_call.clone()).unwrap();
        let mixed_index = SharedMachineIntegerTerm::from_shared(T::Int32, mixed.clone()).unwrap();
        let word = canonical_index(&word_index).unwrap();
        let mixed_result = canonical_index(&mixed_index).unwrap();
        assert_eq!(mixed_result.shared_operand(), Some(&mixed));
        let word = word.shared_operand().unwrap();
        assert!(
            matches!(word.node(), KernelTermNode::MachineWordCall { name, arguments }
            if name == "pure_index" && arguments[1] == matched)
        );
        assert!(!word_call.has_cached_machine_leaf());
        assert!(!mixed.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arms);
        assert_eq!(KernelTermExport::machine(word).unwrap(), expected);
    }

    mod scaling_tests {
        use super::*;
        include!("../../../scaling_tests/kernel/proof/equality_rewrite/shared.rs");
    }

    macro_rules! parity {
        ($name:ident, $ty:ident) => {
            #[test]
            fn $name() {
                differential(T::$ty);
            }
        };
    }
    parity!(exact_rewrite_shared_int8_constructor_parity, Int8);
    parity!(exact_rewrite_shared_uint8_constructor_parity, UInt8);
    parity!(exact_rewrite_shared_int16_constructor_parity, Int16);
    parity!(exact_rewrite_shared_uint16_constructor_parity, UInt16);
    parity!(exact_rewrite_shared_int32_constructor_parity, Int32);
    parity!(exact_rewrite_shared_uint32_constructor_parity, UInt32);
    parity!(exact_rewrite_shared_int64_constructor_parity, Int64);
    parity!(exact_rewrite_shared_uint64_constructor_parity, UInt64);
}
