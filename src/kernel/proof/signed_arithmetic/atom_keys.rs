//! Signed arithmetic atom identities backed by the common structural DAG.
//! The admitted fragment and opaque-atom rule are unchanged; these keys are
//! checking metadata and never replace a written expression.
use super::*;
use crate::kernel::{KernelTerm, KernelTermNode, KernelType, MachineUnaryOp};
use MachineIntegerType as T;
use std::collections::HashMap;

fn variable(variable: Variable) -> KernelTerm {
    if crate::kernel::is_load_variable(&variable)
        && let Some(read) = crate::kernel::eval::registered_scalar_read_term(&variable, T::Int32)
    {
        return read;
    }
    KernelTerm::variable(KernelType::Program(T::Int32.program_type()), variable)
}
fn low_word(value: KernelTerm) -> KernelTerm {
    KernelTerm::machine_cast_shared(
        MachineCastSpelling::UInt32From64,
        T::UInt64,
        T::UInt32,
        value,
    )
}

/// The legacy input is already an explicit tree. Read its prefix tokens once;
/// subsequent claim operations retain only a structural handle.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Reading {
    Signed,
    Native,
}
thread_local! {
    static KEYS: std::cell::RefCell<HashMap<(u64, Reading), Option<SignedArithmeticAtom>>> = Default::default();
    static CANONICAL: std::cell::RefCell<HashMap<u64, KernelTerm>> = Default::default();
}
pub(super) fn clear() {
    KEYS.with(|keys| keys.borrow_mut().clear());
    CANONICAL.with(|keys| keys.borrow_mut().clear());
}
#[cfg(test)]
pub(super) fn cache_len() -> usize {
    KEYS.with(|keys| keys.borrow().len())
}

#[derive(Clone)]
enum Head {
    Call(String),
    Variable(Variable),
    Read(KernelTerm),
    Constant(u32),
    NativeConstant(u64),
    Binary(T, MachineBinaryOp),
    Not,
    LowWord,
    Cast(T, T),
}
fn shape<'a>(
    term: MachineOperandView<'a>,
    reading: Reading,
) -> Option<(Head, Vec<(MachineOperandView<'a>, Reading)>)> {
    let child = |value| vec![(value, reading)];
    let pair = |format, operator, [left, right]: [MachineOperandView<'a>; 2]| {
        (
            Head::Binary(format, operator),
            vec![(left, reading), (right, reading)],
        )
    };
    if let Some(variable) = term.variable() {
        return Some((Head::Variable(*variable), vec![]));
    }
    if let Some(read) = signed_read(term) {
        return Some((Head::Read(read), vec![]));
    }
    if reading == Reading::Native {
        if let Some((T::UInt64, bits)) = term.written_literal_bits() {
            return Some((Head::NativeConstant(bits as u64), vec![]));
        }
        let (
            T::UInt64,
            operator @ (MachineBinaryOp::Add
            | MachineBinaryOp::Subtract
            | MachineBinaryOp::Multiply
            | MachineBinaryOp::Divide
            | MachineBinaryOp::Remainder),
            operands,
        ) = term.binary()?
        else {
            return None;
        };
        return Some(pair(T::UInt64, operator, operands));
    }
    if let Some(bits) = term.written_word32() {
        return Some((Head::Constant(bits), vec![]));
    }
    if let Some((format, operator, operands)) = signed_binary(term) {
        return Some(pair(format, operator, operands));
    }
    if let Some(value) = signed_not(term) {
        return Some((Head::Not, child(value)));
    }
    if let Some((name, arguments)) = term.word_call() {
        let children = (0..arguments.len())
            .map(|i| Some((arguments.get(i)?, reading)))
            .collect::<Option<Vec<_>>>()?;
        return Some((Head::Call(name.to_owned()), children));
    }
    if let Some((inner, source, destination)) = widened_narrowed_operand(term) {
        return Some((Head::Cast(source, destination), child(inner)));
    }
    match term.cast()? {
        (MachineCastSpelling::UInt32From64, _, _, operand) => {
            Some((Head::LowWord, vec![(operand, Reading::Native)]))
        }
        (MachineCastSpelling::Generic, source, destination, operand)
            if destination == T::Int32 && source.format().bits() < 32
                || crate::kernel::is_sign_cast32(source, destination) =>
        {
            Some((Head::Cast(source, destination), child(operand)))
        }
        _ => None,
    }
}

pub(super) fn from_shared(root: &KernelTerm) -> Option<SignedArithmeticAtom> {
    from_operand(MachineOperandView::Shared(root))
}

/// Read each shared producer once per interpretation. A borrowed word never
/// contributes its address to the session cache. Low words are opaque signed
/// observations of the full-width expression, with no bound on that expression.
pub(super) fn from_operand(root: MachineOperandView<'_>) -> Option<SignedArithmeticAtom> {
    enum Task<'a> {
        Visit(MachineOperandView<'a>, Reading),
        Finish(Option<u64>, Reading, Head, usize),
    }
    KEYS.with(|keys| {
        let mut keys = keys.borrow_mut();
        let mut pending = vec![Task::Visit(root, Reading::Signed)];
        let mut results: Vec<Option<SignedArithmeticAtom>> = Vec::new();
        while let Some(task) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            let (id, reading, head, count) = match task {
                Task::Visit(term, reading) => {
                    let id = match term {
                        MachineOperandView::Shared(root) => Some(root.id()),
                        MachineOperandView::Old(_) => None,
                    };
                    if let Some(id) = id
                        && let Some(key) = keys.get(&(id, reading))
                    {
                        results.push(key.clone());
                        continue;
                    }
                    if let Some((name, args)) = term.word_call()
                        && crate::instrumentation::deadline_exceeded_with_work(
                            name.len().saturating_add(args.len()),
                        )
                    {
                        return None;
                    }
                    let Some((head, children)) = shape(term, reading) else {
                        if let Some(id) = id {
                            keys.insert((id, reading), None);
                        }
                        results.push(None);
                        continue;
                    };
                    pending.push(Task::Finish(id, reading, head, children.len()));
                    pending.extend(
                        children
                            .into_iter()
                            .rev()
                            .map(|(child, reading)| Task::Visit(child, reading)),
                    );
                    continue;
                }
                Task::Finish(id, reading, head, count) => (id, reading, head, count),
            };
            let operands = results
                .drain(results.len() - count..)
                .collect::<Option<Vec<_>>>();
            let result = operands.map(|operands| {
                let all_parts = operands.iter().all(|operand| operand.opaque_parts);
                let small_word_literal = matches!(&head, Head::Constant(value) if *value <= 31)
                    || operands.iter().any(|operand| operand.small_word_literal);
                let (node, root_opaque, parts) = match head {
                    Head::Call(name) => (
                        KernelTerm::signed_atom_key_call(
                            name,
                            operands.into_iter().map(|operand| operand.key).collect(),
                        ),
                        true,
                        all_parts,
                    ),
                    Head::Variable(v) => (variable(v), true, true),
                    Head::Read(read) => (read.with_machine_observation_type(T::Int32), true, true),
                    Head::Constant(v) => (KernelTerm::int32_literal(v), false, true),
                    Head::NativeConstant(v) => (
                        KernelTerm::machine_word(T::UInt64, u128::from(v)),
                        false,
                        true,
                    ),
                    Head::Binary(format, operator) => (
                        KernelTerm::machine_binary_shared(
                            format,
                            operator,
                            [operands[0].key.clone(), operands[1].key.clone()],
                        ),
                        false,
                        reading == Reading::Native && all_parts,
                    ),
                    Head::Not => (
                        KernelTerm::machine_unary_shared(
                            T::Int32,
                            MachineUnaryOp::BitwiseNot,
                            operands[0].key.clone(),
                        ),
                        false,
                        false,
                    ),
                    Head::LowWord => (low_word(operands[0].key.clone()), true, all_parts),
                    Head::Cast(source, destination) => {
                        let widening = destination == T::Int32 && source.format().bits() < 32;
                        (
                            KernelTerm::machine_cast_shared(
                                MachineCastSpelling::Generic,
                                source,
                                destination,
                                operands[0].key.clone(),
                            ),
                            widening,
                            widening && all_parts,
                        )
                    }
                };
                SignedArithmeticAtom {
                    key: node,
                    opaque_root: root_opaque && parts,
                    opaque_parts: parts,
                    small_word_literal,
                }
            });
            if let Some(id) = id {
                keys.insert((id, reading), result.clone());
            }
            results.push(result);
        }
        results.pop()?
    })
}

/// Keep the written arithmetic operators and compose generic casts. A read
/// selects its canonical value at the declared width. Integer conversions
/// outside the certificate grammar are refused without an export.
pub(super) fn canonical_arithmetic(root: &KernelTerm) -> Option<KernelTerm> {
    CANONICAL.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand],
                _ => vec![],
            };
            if !finish && !children.is_empty() {
                pending.push((term, true));
                pending.extend(children.into_iter().map(|child| (child, false)));
                continue;
            }
            let value = match term.node() {
                KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::MachineWordCall { .. } => {
                    canonical_atom_operand(MachineOperandView::Shared(term))?
                }
                KernelTermNode::Variable(_) | KernelTermNode::MachineLiteral(_) => term.clone(),
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => KernelTerm::machine_binary_shared(
                    *format,
                    *operator,
                    arguments.each_ref().map(|v| cache[&v.id()].clone()),
                ),
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => KernelTerm::machine_unary_shared(
                    *format,
                    *operator,
                    cache[&operand.id()].clone(),
                ),
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => {
                    let operand = cache[&operand.id()].clone();
                    if *encoding == MachineCastSpelling::Generic {
                        operand.checking_machine_cast_preserving_sign_pairs(*source, *destination)
                    } else {
                        KernelTerm::machine_cast_shared(*encoding, *source, *destination, operand)
                    }
                }
                _ => return None,
            };
            cache.insert(term.id(), value);
        }
        Some(cache[&root.id()].clone())
    })
}

pub(super) fn from_observation(root: &KernelTerm, format: T) -> Option<SignedArithmeticAtom> {
    if format != T::Int32 && format.format().bits() >= 32 {
        return None;
    }
    let mut value = canonical_arithmetic(root)?;
    if format != T::Int32 {
        value = value.checking_machine_cast_preserving_sign_pairs(format, T::Int32);
    }
    from_shared(&value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTermExport, VerificationSession};

    #[test]
    fn signed_observations_only_admit_supported_casts() {
        let _session = VerificationSession::enter();
        let input = KernelTerm::variable(
            KernelType::Program(T::Int8.program_type()),
            Variable(1006400),
        );
        let source = KernelTerm::variable(
            KernelType::Program(T::Int32.program_type()),
            Variable(1006400),
        );
        let exports = KernelTermExport::machine_export_count();
        let widened = from_observation(&input, T::Int8).unwrap();
        assert!(widened.is_opaque_root());
        assert_eq!(
            widened.key,
            KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                T::Int8,
                T::Int32,
                source.clone()
            )
        );
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            T::Int32,
            T::UInt8,
            source.clone(),
        );
        assert!(from_shared(&cast).is_none());
        let observed = from_observation(&cast, T::UInt8).unwrap();
        assert_eq!(observed.key, cast);
        assert!(!observed.is_opaque_root());
        assert!(from_observation(&source, T::UInt32).is_none());
        assert!(from_observation(&source, T::UInt64).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn pure_application_keys_retain_argument_order() {
        let _session = VerificationSession::enter();
        let x = variable(Variable(1006400));
        let y = variable(Variable(1006401));
        let call = |arguments| crate::kernel::test_terms::word_call(T::Int32, "f", arguments);
        let first = from_shared(&call(vec![x.clone(), y.clone()])).unwrap();
        let second = from_shared(&call(vec![y, x])).unwrap();
        assert!(first.is_opaque_root());
        assert_ne!(first, second);
    }

    mod scaling_tests {
        use super::*;

        include!("../../../scaling_tests/kernel/proof/signed_arithmetic/atom_keys.rs");
    }
}
