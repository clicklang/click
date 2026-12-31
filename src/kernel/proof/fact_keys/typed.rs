//! Keys for a typed argument or logical connective. The enclosing result
//! type does not choose how to read a slot. Scalar arithmetic and reads keep
//! their established identity and load admission rules. No argument is
//! exported to discover its type, including nested choices.
use super::*;
use crate::kernel::primitives::structure::{
    BindingStack, Declaration, Head, Operation, Slot, Step, WalkError, WalkResult, carrier,
};
use crate::kernel::{BooleanOperandView as Truth, KernelType, MachineOperandView as Word};
use crate::kernel::{KernelFoldIndex, KernelIntegerOperator};
use AlphaAlgebraicKey as Algebraic;
use AlphaConditionKey as Condition;
use AlphaIntegerNode as Integer;
use AlphaProgramValueKey as Value;
use AlphaPureFunctionArgumentKey as Argument;

#[derive(Clone)]
enum Key {
    // The parent machine application must number all its scalar inputs
    // together. Only that owner consumes this marker at the matching slot.
    MachineSlot,
    Logical(Canonical<Condition>),
    Argument(Argument),
}

impl Key {
    fn logical(self) -> Option<Canonical<Condition>> {
        match self {
            Self::Logical(key) => Some(key),
            _ => None,
        }
    }

    /// A logical condition in a value position has the stored byte spelling
    /// chosen by Boolean formation. An actual program byte stays a byte.
    fn argument(self) -> Argument {
        match self {
            Self::MachineSlot => unreachable!("machine slot outside a machine call"),
            Self::Argument(argument) => argument,
            Self::Logical(condition) => {
                let leaf = match condition.node() {
                    Condition::Constant(value) => AlphaBitvectorKey::MachineIntegerConstant(
                        crate::kernel::MachineIntegerConstant::from_bits(
                            MachineIntegerType::UInt8,
                            u128::from(*value),
                        )
                        .expect("byte Boolean"),
                    ),
                    _ => AlphaBitvectorKey::BoolCast(MachineIntegerType::UInt8, condition),
                };
                Argument::value(Value::Scalar(
                    ProgramType::Bool,
                    AlphaMachineKey {
                        nodes: vec![AlphaMachineNode::Leaf(leaf)],
                        root: 0,
                    },
                ))
            }
        }
    }

    fn value(self) -> Option<Canonical<Value>> {
        let Argument::Value(value) = self.argument() else {
            return None;
        };
        Some(value)
    }

    fn integer(self) -> Option<AlphaIntegerKey> {
        let Self::Argument(Argument::Integer(key)) = self else {
            return None;
        };
        Some(key)
    }

    fn endpoint(self) -> Option<AlphaMachineKey> {
        let value = self.value()?;
        let Value::Scalar(_, key) = value.node() else {
            return None;
        };
        Some(key.clone())
    }

    fn algebraic(self) -> Option<Canonical<Algebraic>> {
        let Self::Argument(Argument::Algebraic(value)) = self else {
            return None;
        };
        Some(value)
    }
}

/// A selected match is a leaf for its surrounding machine arithmetic.
/// Fold all nested arm bodies on one typed worklist, then give the enclosing
/// scalar node table its shallow leaf. A recursive key per arm expands a DAG
/// with two references to the same inner match at every level.
pub(super) fn machine_match<const LOADS: bool>(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<AlphaBitvectorKey> {
    let value = key::<LOADS>(root, bindings, next, false)?.value()?;
    let Value::Scalar(_, graph) = value.node() else {
        return None;
    };
    match graph.nodes.get(graph.root)? {
        AlphaMachineNode::Leaf(leaf) => Some(leaf.clone()),
        _ => None,
    }
}

pub(super) fn boolean_word(root: &KernelTerm) -> Option<KernelTerm> {
    Some(match root.node() {
        KernelTermNode::BoolLiteral(value) => crate::kernel::RetainedBool::literal(*value)
            .operand_root()
            .clone(),
        _ => KernelTerm::bool_cast(MachineIntegerType::UInt8, root.clone()).ok()?,
    })
}

/// Some owners (machine arithmetic and stored calls) invoke the typed
/// folder on a selected argument. A shared subtree may reenter here through
/// different owners. Share *completed* results within this key construction
/// only, without confusing the load and comparison policies of its callers.
#[derive(Default)]
pub(super) struct Roots(HashMap<Request, Key>);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Request {
    root: u64,
    scopes: (u64, u64),
    depth: usize,
    loads: bool,
    state_aware: bool,
    state_binder: Option<Variable>,
    unchanged: bool,
}

fn key<const LOADS: bool>(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
    unchanged: bool,
) -> Option<Key> {
    // Registered read definitions use their own cache and cycle checks.
    let request = (bindings.registered_load_stack.is_empty()
        && bindings.pointer_load_stack.is_empty())
    .then_some(Request {
        root: root.id(),
        scopes: (bindings.integer_scope, bindings.bitvector_scope),
        depth: *next,
        loads: LOADS,
        state_aware: bindings.state_aware,
        state_binder: bindings.checked_state_binder,
        unchanged,
    });
    if let Some(request) = &request
        && let Some(previous) = bindings.roots.0.get(request).cloned()
    {
        alpha_work_checkpoint(bindings, 1)?;
        return Some(previous);
    }
    let mut keys = Keys::<LOADS> {
        bindings,
        next,
        scopes: Vec::new(),
        unchanged_in_comparisons: unchanged,
    };
    let result = root.fold_scoped(&mut keys).ok()?;
    if let Some(request) = request {
        bindings.roots.0.insert(request, result.clone());
    }
    Some(result)
}

pub(super) fn argument<const LOADS: bool>(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<Argument> {
    Some(key::<LOADS>(root, bindings, next, false)?.argument())
}

pub(super) fn integer(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
    unchanged_in_comparisons: bool,
) -> Option<AlphaIntegerKey> {
    let root = crate::kernel::machine_integer::comparison::written_integer_operand_root(root);
    key::<false>(root, bindings, next, unchanged_in_comparisons)?.integer()
}

pub(super) fn algebraic<const LOADS: bool>(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<Algebraic> {
    Some(
        key::<LOADS>(root, bindings, next, false)?
            .algebraic()?
            .node()
            .clone(),
    )
}

pub(super) fn condition<const LOADS: bool>(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<Condition> {
    Some(
        key::<LOADS>(root, bindings, next, false)?
            .logical()?
            .node()
            .clone(),
    )
}

pub(super) fn address_condition<const LOADS: bool>(
    root: &KernelTerm,
    bindings: &mut AlphaBindings,
    next: &mut usize,
) -> Option<Condition> {
    use KernelTermNode as N;
    Some(match root.node() {
        N::AddressOffsetEqual { arguments: [a, b] } => Condition::AddressOffsetEqual(
            pointer_keys::alpha_offset::<LOADS>(a, bindings, next)?,
            pointer_keys::alpha_offset::<LOADS>(b, bindings, next)?,
        ),
        N::AddressEqual {
            arguments: [a, b], ..
        } => Condition::AddressEqual(
            pointer_keys::alpha_address::<LOADS>(a, bindings, next)?,
            pointer_keys::alpha_address::<LOADS>(b, bindings, next)?,
        ),
        N::PointerEqual(pair) => {
            let [a, b] = pair.arguments();
            Condition::PointerEqual(
                Canonical::new(pointer_keys::alpha_value::<LOADS>(a, bindings, next)?),
                Canonical::new(pointer_keys::alpha_value::<LOADS>(b, bindings, next)?),
            )
        }
        _ => return None,
    })
}

struct Keys<'a, const LOADS: bool> {
    bindings: &'a mut AlphaBindings,
    next: &'a mut usize,
    scopes: Vec<AlphaFrame>,
    unchanged_in_comparisons: bool,
}

impl<const LOADS: bool> Operation for Keys<'_, LOADS> {
    type Value = Key;

    fn checkpoint(&mut self, units: usize) -> WalkResult<()> {
        alpha_work_checkpoint(self.bindings, units).ok_or(WalkError::Work)
    }

    fn push_scope(&mut self, declarations: &[Declaration]) -> WalkResult<()> {
        let names = declarations.iter().map(|(name, ty)| (carrier(ty), *name));
        let frame = self
            .bindings
            .push(self.next, names)
            .ok_or(WalkError::Invalid)?;
        self.scopes.push(frame);
        Ok(())
    }

    fn pop_scope(&mut self) {
        self.bindings
            .pop(self.next, self.scopes.pop().expect("alpha frame"));
    }

    fn input(&mut self, parent: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<Key>> {
        // Keep scalar producers in a single local DAG. Traverse the
        // remaining typed arguments here, on the same worklist as their
        // enclosing expression, including alternating Integer/word calls.
        let machine_call = match parent.node().layer().head {
            Head::Call(_) => parent.ty().machine_integer_type().is_some(),
            Head::FloatCall(call) => {
                if call.shared_machine_arguments[slot.index].is_some() {
                    return Ok(Some(Key::MachineSlot));
                }
                true
            }
            _ => false,
        };
        if machine_call
            && (slot.value.ty() == &KernelType::Bool
                || matches!(slot.value.ty(), KernelType::Program(ty) if scalar_argument_type(*ty))
                || slot.value.written_scalar_slot().is_some()
                || slot.value.written_argument().is_some())
        {
            return Ok(Some(Key::MachineSlot));
        }
        if slot.index < 2
            && let Head::Fold(fold) = parent.node().layer().head
            && parent.ty() == &KernelType::Integer
            && fold.index != KernelFoldIndex::Integer
        {
            // Both machine endpoint forms are keyed through the historical
            // int32 reading. The index type itself remains part of the head.
            if !slot.value.is_shared_machine_operand() {
                return Err(WalkError::Opaque);
            }
            let word = slot
                .value
                .with_machine_observation_type(MachineIntegerType::Int32);
            let key = alpha_machine_key::<false>(Word::Shared(&word), self.bindings, self.next)
                .ok_or(WalkError::Opaque)?;
            return Ok(Some(Key::Argument(Argument::value(Value::Scalar(
                ProgramType::Int32,
                key,
            )))));
        }
        Ok(None)
    }

    fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<Key>> {
        self.select(term).ok_or(WalkError::Opaque)
    }

    fn finish(&mut self, term: &KernelTerm, _: &BindingStack, inputs: Vec<Key>) -> WalkResult<Key> {
        self.combine(term, inputs).ok_or(WalkError::Invalid)
    }
}

impl<const LOADS: bool> Keys<'_, LOADS> {
    fn select(&mut self, term: &KernelTerm) -> Option<Step<Key>> {
        let head = term.node().layer().head;
        let bindings = &mut *self.bindings;
        let next = &mut *self.next;
        if self.unchanged_in_comparisons
            && !matches!(
                term.node(),
                KernelTermNode::IntegerLiteral(_)
                    | KernelTermNode::Variable(_)
                    | KernelTermNode::IntegerOperation { .. }
            )
            && !matches!(head, Head::Fold(fold) if fold.index == KernelFoldIndex::Integer)
        {
            return None;
        }
        let key = if let Some(slot) = term.written_scalar_slot() {
            alpha_application_slot_key::<LOADS>(
                crate::kernel::ApplicationArgumentView::Scalar(slot),
                bindings,
                next,
            )?
        } else if let Some(written) = term.written_argument() {
            alpha_pure_function_argument_key_with_bindings::<LOADS>(written, bindings, next)?
        } else if matches!(
            head,
            Head::Array(_) | Head::Parameter | Head::ObservedPointer
        ) {
            return Some(Step::Descend);
        } else if term.ty() == &KernelType::Bool {
            let condition = if let Some(application) = term.written_boolean_application() {
                alpha_boolean_application_key::<LOADS>(application, bindings, next)?
            } else if matches!(
                head,
                Head::Call(_)
                    | Head::If
                    | Head::BoolEqual
                    | Head::AlgebraicEqual
                    | Head::PointerTermEqual
            ) {
                return Some(Step::Descend);
            } else {
                alpha_condition_view_key::<LOADS>(Truth::Shared(term), bindings, next)?
            };
            return Some(Step::Done(Key::Logical(Canonical::new(condition))));
        } else if let Some(pointer) = term.pointer_payload() {
            Argument::value(pointer_keys::alpha_value::<LOADS>(pointer, bindings, next)?)
        } else {
            match term.ty() {
                // The Integer observation has always required the stricter
                // variable/load policy even in a load-aware outer key.
                KernelType::Integer if LOADS => {
                    Argument::Integer(integer(term, bindings, next, false)?)
                }
                KernelType::Integer => {
                    let node =
                        match term.node() {
                            KernelTermNode::IntegerLiteral(value) => {
                                alpha_work_checkpoint(
                                    bindings,
                                    (value.bits() as usize).saturating_add(1),
                                )?;
                                Integer::Constant(value.clone())
                            }
                            KernelTermNode::Variable(name) => Integer::Variable(
                                alpha_variable_key::<false>(*name, &bindings.names.integer)?,
                            ),
                            KernelTermNode::MachineObservation { format, operand } => {
                                fold_keys::observed_word_key(*format, operand, bindings, next)?
                            }
                            _ => return Some(Step::Descend),
                        };
                    Argument::Integer(Canonical::new(node))
                }
                KernelType::Algebraic(ty) => {
                    let key = match term.node() {
                        KernelTermNode::TypeValue(key) => Algebraic::TypeValue(key.clone()),
                        KernelTermNode::Variable(name) => Algebraic::Variable(
                            ty.clone(),
                            bindings
                                .names
                                .get(BindingCarrier::Algebraic, *name)
                                .map_or(AlphaVariableKey::Free(*name), AlphaVariableKey::Bound),
                        ),
                        KernelTermNode::AlgebraicRead(read) => {
                            let (point, address) = read.parts();
                            Algebraic::MemoryLoad {
                                algebraic_type: ty.clone(),
                                carrier: alpha_machine_read_key::<LOADS>(
                                    point,
                                    address.written().ok()?,
                                    LoadKind::of_algebraic(ty),
                                    bindings,
                                    next,
                                )?,
                            }
                        }
                        _ => return Some(Step::Descend),
                    };
                    Argument::Algebraic(Canonical::new(key))
                }
                KernelType::Program(ty) if ty.is_pointer() => {
                    return Some(Step::Descend);
                }
                KernelType::Program(ty)
                    if matches!(head, Head::FloatCall(_))
                        || (matches!(head, Head::Match(_))
                            && MachineIntegerType::from_program_type(*ty).is_some())
                        || (matches!(head, Head::Call(_))
                            && MachineIntegerType::from_program_type(*ty).is_some()
                            && term.captured_machine_application().is_none()) =>
                {
                    return Some(Step::Descend);
                }
                KernelType::Program(ProgramType::Void) => Argument::value(Value::Void),
                KernelType::Program(ty) => {
                    let source;
                    let word = if *ty == ProgramType::Bool
                        && let Head::Variable(name) = head
                    {
                        source = crate::kernel::RetainedBool::byte_variable(name);
                        source.operand_view()
                    } else {
                        Word::Shared(term)
                    };
                    Argument::value(Value::Scalar(
                        *ty,
                        alpha_machine_key::<LOADS>(word, bindings, next)?,
                    ))
                }
                _ => return None,
            }
        };
        Some(Step::Done(Key::Argument(key)))
    }

    fn combine(&mut self, term: &KernelTerm, inputs: Vec<Key>) -> Option<Key> {
        let mut inputs = inputs.into_iter();
        let condition = |c| Key::Logical(Canonical::new(c));
        let algebraic = |key| Key::Argument(Argument::Algebraic(Canonical::new(key)));
        let value = |v| Key::Argument(Argument::value(v));
        let integer = |node| Key::Argument(Argument::Integer(Canonical::new(node)));
        let head = term.node().layer().head;
        if term.ty() == &KernelType::Integer {
            return Some(integer(match head {
                Head::Integer(operator) => {
                    let left = inputs.next()?.integer()?;
                    let operator = match operator {
                        KernelIntegerOperator::Negate => {
                            return Some(integer(Integer::Negate(left)));
                        }
                        KernelIntegerOperator::Add => IntegerTermBinaryOp::Add,
                        KernelIntegerOperator::Subtract => IntegerTermBinaryOp::Subtract,
                        KernelIntegerOperator::Multiply => IntegerTermBinaryOp::Multiply,
                        KernelIntegerOperator::TruncatingQuotient => {
                            IntegerTermBinaryOp::TruncatingQuotient
                        }
                        KernelIntegerOperator::TruncatingRemainder => {
                            IntegerTermBinaryOp::TruncatingRemainder
                        }
                    };
                    Integer::Binary {
                        operator,
                        left,
                        right: inputs.next()?.integer()?,
                    }
                }
                Head::Call(name) => Integer::PureFunctionApplication {
                    name: name.into(),
                    arguments: inputs.map(Key::argument).collect(),
                },
                Head::If => Integer::If {
                    condition: inputs.next()?.logical()?,
                    then_term: inputs.next()?.integer()?,
                    else_term: inputs.next()?.integer()?,
                },
                Head::Fold(fold) => {
                    let (start, end) = (inputs.next()?, inputs.next()?);
                    let index = match fold.index {
                        KernelFoldIndex::Integer => {
                            AlphaIntegerRangeIndex::Integer(start.integer()?, end.integer()?)
                        }
                        KernelFoldIndex::Int32 => {
                            AlphaIntegerRangeIndex::Int32(start.endpoint()?, end.endpoint()?)
                        }
                        KernelFoldIndex::UInt64 => {
                            AlphaIntegerRangeIndex::UInt64(start.endpoint()?, end.endpoint()?)
                        }
                    };
                    Integer::RangeFold {
                        index,
                        initial: inputs.next()?.integer()?,
                        accumulator: *self.next,
                        item: self.next.checked_add(1)?,
                        body: inputs.next()?.integer()?,
                    }
                }
                Head::Match(m) => Integer::AlgebraicMatch {
                    scrutinee: inputs.next()?.algebraic()?,
                    arms: m
                        .arms
                        .iter()
                        .zip(inputs)
                        .map(|(arm, body)| match_keys::retained_arm(arm, body.integer()?))
                        .collect::<Option<_>>()?,
                },
                _ => return None,
            }));
        }
        Some(match head {
            Head::Match(m) if let KernelType::Algebraic(ty) = term.ty() => {
                algebraic(Algebraic::Match {
                    algebraic_type: ty.clone(),
                    scrutinee: inputs.next()?.algebraic()?,
                    arms: m
                        .arms
                        .iter()
                        .zip(inputs)
                        .map(|(arm, body)| match_keys::retained_arm(arm, body.algebraic()?))
                        .collect::<Option<_>>()?,
                })
            }
            Head::Match(m) if let KernelType::Program(ty) = term.ty() => {
                let scrutinee = inputs.next()?.algebraic()?;
                let arms = m
                    .arms
                    .iter()
                    .zip(inputs)
                    .map(|(arm, body)| match_keys::retained_arm(arm, body.value()?))
                    .collect::<Option<_>>()?;
                if ty.is_pointer() {
                    return Some(value(Value::PointerMatch(*ty, scrutinee, arms)));
                }
                let leaf = AlphaBitvectorKey::AlgebraicMatch(scrutinee, arms);
                value(Value::Scalar(
                    *ty,
                    AlphaMachineKey {
                        nodes: vec![AlphaMachineNode::Leaf(leaf)],
                        root: 0,
                    },
                ))
            }
            Head::ObservedPointer => inputs.next()?,
            Head::Parameter => value(Value::Parameter(Box::new(
                inputs.next()?.algebraic()?.node().clone(),
            ))),
            Head::Array(point) => Key::Argument(Argument::ArrayRef {
                memory: match point {
                    Some(p) => Some(alpha_point_key(p, self.bindings)?),
                    None => None,
                },
                pointer: inputs.next()?.value()?,
                element_type: term.ty().array_reference_element()?,
            }),
            Head::Call(_) | Head::FloatCall(_) if let KernelType::Program(ty) = term.ty() => {
                let (name, selected) = match head {
                    Head::Call(name) => (name, None),
                    Head::FloatCall(call) => {
                        (call.name.as_str(), Some(&call.shared_machine_arguments))
                    }
                    _ => unreachable!(),
                };
                let arguments = term
                    .node()
                    .layer()
                    .slots()
                    .zip(inputs)
                    .map(|(slot, input)| match input {
                        Key::MachineSlot => {
                            match selected.and_then(|words| words[slot.index].as_ref()) {
                                Some(word) => MachineInput::Machine(word),
                                None => MachineInput::Root(slot.value),
                            }
                        }
                        key => MachineInput::Typed(key.argument()),
                    })
                    .collect();
                let key = machine_key::<LOADS>(
                    MachineSource::Call(name, arguments),
                    self.bindings,
                    self.next,
                )?;
                value(Value::Scalar(*ty, key))
            }
            Head::Call(name) => condition(Condition::BoolApplication {
                name: name.into(),
                arguments: inputs.map(Key::argument).collect(),
            }),
            Head::AlgebraicCall(call) => algebraic(Algebraic::PureFunctionApplication {
                algebraic_type: call.algebraic_type.clone(),
                name: call.name.clone(),
                arguments: inputs.map(Key::argument).collect(),
            }),
            head @ (Head::Constructor(_) | Head::Package(_)) => algebraic(Algebraic::Data {
                algebraic_type: match term.ty() {
                    KernelType::Algebraic(ty) => ty.clone(),
                    _ => return None,
                },
                head: match head {
                    Head::Constructor(c) => AlphaDataHead::Variant(c.variant.clone()),
                    Head::Package(op) => AlphaDataHead::Package(op.clone()),
                    _ => unreachable!(),
                },
                fields: inputs
                    .map(|input| {
                        Some(match input.argument() {
                            Argument::Value(v) => AlphaAlgebraicValueKey::Program(v),
                            Argument::Algebraic(v) => AlphaAlgebraicValueKey::Algebraic(v),
                            Argument::Integer(v) => AlphaAlgebraicValueKey::Integer(v),
                            Argument::ArrayRef { .. } => return None,
                        })
                    })
                    .collect::<Option<_>>()?,
            }),
            Head::If => {
                let guard = inputs.next()?.logical()?;
                let (yes, no) = (inputs.next()?, inputs.next()?);
                match term.ty() {
                    KernelType::Bool => {
                        condition(Condition::BoolIf(guard, yes.logical()?, no.logical()?))
                    }
                    KernelType::Algebraic(_) => {
                        algebraic(Algebraic::Choice(guard, yes.algebraic()?, no.algebraic()?))
                    }
                    KernelType::Program(ty) => {
                        value(Value::Choice(*ty, guard, yes.value()?, no.value()?))
                    }
                    _ => return None,
                }
            }
            Head::BoolEqual => condition(Condition::BoolEqual(
                inputs.next()?.logical()?,
                inputs.next()?.logical()?,
            )),
            Head::PointerTermEqual => condition(Condition::PointerEqual(
                inputs.next()?.value()?,
                inputs.next()?.value()?,
            )),
            Head::AlgebraicEqual => condition(Condition::AlgebraicEqual(
                inputs.next()?.algebraic()?,
                inputs.next()?.algebraic()?,
            )),
            _ => return None,
        })
    }
}
