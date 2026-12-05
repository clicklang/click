use super::exact_key::ExactCastKey;
use super::*;
use crate::kernel::RetainedProgramValue;
use crate::kernel::execution_value::WrittenOperandLeaf;
use crate::kernel::execution_value::storage_keys::AlgebraicStorageKey;

/// An exact prefix spelling that a slot owns before its parent supplies a type.
#[derive(Debug)]
pub(crate) struct WrittenCompound {
    parts: Box<[WrittenCompoundPart]>,
    has_written_source: bool,
    native: OnceLock<OldMachineTerm>,
    exact_cast_key: OnceLock<Option<ExactCastKey>>,
}

#[derive(Debug)]
pub(crate) enum WrittenCompoundPart {
    Cast(MachineCastSpelling, MachineIntegerType, MachineIntegerType),
    Choice(StoredConditionTerm),
    Fold(Variable, Variable),
    Match(StoredAlgebraicTerm, Box<[WrittenMatchDeclaration]>),
    Atom(WrittenOperandLeaf),
    Leaf(WrittenWordSlot),
}

#[derive(Debug)]
pub(crate) struct WrittenMatchDeclaration {
    pub(in crate::kernel) variant: String,
    pub(in crate::kernel) bindings: Vec<WrittenMatchBinding>,
    binding_names: BindingNames,
}

#[derive(Debug)]
pub(crate) enum WrittenMatchBinding {
    Program(RetainedProgramValue),
    Integer(StoredIntegerTerm),
    Algebraic(StoredAlgebraicTerm),
}

impl From<AlgebraicValue> for WrittenMatchBinding {
    fn from(value: AlgebraicValue) -> Self {
        match value {
            AlgebraicValue::Program(value) => Self::Program(value.into()),
            AlgebraicValue::Integer(value) => Self::Integer(value.into()),
            AlgebraicValue::Algebraic(value) => Self::Algebraic(value.into()),
        }
    }
}

impl WrittenMatchBinding {
    pub(in crate::kernel) fn machine_variable(&self) -> Option<Variable> {
        let Self::Program(value) = self else {
            return None;
        };
        MachineIntegerType::from_program_type(value.program_type())?;
        match value.written_machine_leaf()? {
            WrittenMachineLeaf::Variable(variable) => Some(variable),
            _ => None,
        }
    }

    pub(in crate::kernel) fn written(&self) -> AlgebraicValue {
        match self {
            Self::Program(value) => AlgebraicValue::Program(value.old_form().clone()),
            Self::Integer(value) => AlgebraicValue::Integer(value.old_form().clone()),
            Self::Algebraic(value) => AlgebraicValue::Algebraic(value.old_form().clone()),
        }
    }

    pub(in crate::kernel) fn key(&self) -> AlgebraicStorageKey {
        match self {
            Self::Program(value) => AlgebraicStorageKey::stored_program_field(value.storage_key()),
            Self::Integer(value) => value.root().map_or_else(
                || {
                    AlgebraicStorageKey::native_field(&AlgebraicValue::Integer(
                        value.old_form().clone(),
                    ))
                },
                AlgebraicStorageKey::field,
            ),
            Self::Algebraic(value) => AlgebraicStorageKey::field(&value.kernel_operand()),
        }
    }
}

impl WrittenCompound {
    pub(super) fn new(word: OldMachineTerm) -> Self {
        use OldMachineTerm as Old;
        use WrittenCompoundPart as Part;

        let mut pending = vec![word];
        let mut parts = Vec::new();
        while let Some(word) = pending.pop() {
            parts.push(match word {
                Old::Cast {
                    spelling,
                    from,
                    to,
                    value,
                } => {
                    pending.push(*value);
                    Part::Cast(spelling, from, to)
                }
                Old::If {
                    condition,
                    then_term,
                    else_term,
                } => {
                    pending.extend([*else_term, *then_term]);
                    Part::Choice(condition)
                }
                Old::RangeFold {
                    start,
                    end,
                    initial,
                    accumulator,
                    item,
                    body,
                } => {
                    pending.extend([*body, *initial, *end, *start]);
                    Part::Fold(accumulator, item)
                }
                Old::AlgebraicMatch { scrutinee, arms } => {
                    let mut declarations = Vec::with_capacity(arms.len());
                    let mut bodies = Vec::with_capacity(arms.len());
                    for arm in arms {
                        declarations.push(WrittenMatchDeclaration {
                            variant: arm.variant,
                            bindings: arm.bindings.into_iter().map(Into::into).collect(),
                            binding_names: arm.binding_names,
                        });
                        bodies.push(arm.body);
                    }
                    pending.extend(bodies.into_iter().rev());
                    Part::Match((*scrutinee).into(), declarations.into_boxed_slice())
                }
                leaf => match WrittenOperandLeaf::from_word(&leaf) {
                    Some(atom) => Part::Atom(atom),
                    None => Part::Leaf(leaf.into()),
                },
            });
        }
        let has_written_source = parts.iter().any(|part| match part {
            Part::Cast(..) | Part::Atom(_) => false,
            Part::Choice(_) | Part::Fold(..) | Part::Match(..) => true,
            Part::Leaf(slot) => slot.has_written_source(),
        });
        Self {
            parts: parts.into_boxed_slice(),
            has_written_source,
            native: OnceLock::new(),
            exact_cast_key: OnceLock::new(),
        }
    }

    pub(in crate::kernel::primitives::kernel_term) fn has_written_source(&self) -> bool {
        self.has_written_source
    }

    pub(in crate::kernel) fn parts(&self) -> &[WrittenCompoundPart] {
        &self.parts
    }

    pub(super) fn exact_cast_key(&self) -> Option<&ExactCastKey> {
        if !matches!(self.parts.first(), Some(WrittenCompoundPart::Cast(..))) {
            return None;
        }
        self.exact_cast_key
            .get_or_init(|| ExactCastKey::from_parts(&self.parts))
            .as_ref()
    }

    pub(super) fn word(&self) -> &OldMachineTerm {
        use OldMachineTerm as Old;
        use WrittenCompoundPart as Part;

        self.native.get_or_init(|| {
            let mut values = Vec::new();
            for part in self.parts.iter().rev() {
                let word = match part {
                    Part::Cast(spelling, from, to) => Old::Cast {
                        spelling: *spelling,
                        from: *from,
                        to: *to,
                        value: Box::new(values.pop().expect("cast operand")),
                    },
                    Part::Choice(condition) => Old::If {
                        condition: condition.clone(),
                        then_term: Box::new(values.pop().expect("then branch")),
                        else_term: Box::new(values.pop().expect("else branch")),
                    },
                    Part::Fold(accumulator, item) => Old::RangeFold {
                        start: Box::new(values.pop().expect("fold start")),
                        end: Box::new(values.pop().expect("fold end")),
                        initial: Box::new(values.pop().expect("fold initial value")),
                        accumulator: *accumulator,
                        item: *item,
                        body: Box::new(values.pop().expect("fold body")),
                    },
                    Part::Match(scrutinee, declarations) => Old::AlgebraicMatch {
                        scrutinee: Box::new(scrutinee.old_form().clone()),
                        arms: declarations
                            .iter()
                            .map(|arm| AlgebraicBitvectorMatchArm {
                                variant: arm.variant.clone(),
                                bindings: arm
                                    .bindings
                                    .iter()
                                    .map(WrittenMatchBinding::written)
                                    .collect(),
                                body: values.pop().expect("match arm"),
                                binding_names: arm.binding_names.clone(),
                            })
                            .collect(),
                    },
                    Part::Atom(leaf) => leaf.word(),
                    Part::Leaf(slot) => slot.word().clone(),
                };
                values.push(word);
            }
            values.pop().expect("written compound operand")
        })
    }

    #[cfg(test)]
    pub(super) fn has_native_output(&self) -> bool {
        self.native.get().is_some()
    }
}
