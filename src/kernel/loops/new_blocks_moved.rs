//! Whether a loop body may move a pointer to a block that is new at its entry.
//!
//! A loop head knows a local the body assigns, and a cell the body writes,
//! only as an unknown value. When some statement of the body can take such a
//! pointer from where the entry has it, any of them may be one.

use super::*;

/// Where a loop may leave such a pointer.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct NewBlocksMoved {
    /// In memory, through a store, a copy or a call.
    pub(super) stored: bool,
    /// In these pointer locals, which the body changes.
    pub(super) assigned: BTreeSet<BindingName>,
}

/// Looks at each statement and expression of `body` a fixed number of times. A
/// block the body makes and keeps is the caller's to count.
pub(super) fn new_blocks_moved(
    body: &ProgramStatement,
    entry: &ExecutionState,
    escaped: &BTreeSet<BindingName>,
) -> NewBlocksMoved {
    if !entry.memory().has_a_new_block() {
        return NewBlocksMoved::default();
    }
    let mut search = Search {
        entry,
        escaped,
        declared: BTreeSet::new(),
        pointer_steps: BTreeSet::new(),
    };
    search.note_pointers(body);
    let moves = search.moves_one(body);
    let mut assigned = BTreeSet::new();
    collect_loop_modified_locals(body, &mut assigned);
    if statement_may_write_memory(entry, body) {
        assigned.extend(escaped.iter().cloned());
    }
    // One that no statement moved may still be where it was at entry.
    assigned.retain(|name| {
        !entry.locals.is_global_object(name)
            && match entry.locals.binding(name) {
                Some(
                    LocalBinding::Object { program_type, .. }
                    | LocalBinding::UninitializedObject { program_type, .. },
                ) if program_type.is_pointer() => moves || holds_one_at_entry(name, entry),
                _ => false,
            }
    });
    NewBlocksMoved {
        stored: moves && statement_may_store_a_pointer(body, entry, escaped),
        assigned,
    }
}

fn holds_one_at_entry(name: &BindingName, entry: &ExecutionState) -> bool {
    entry
        .locals()
        .get(name)
        .and_then(|value| value.pointer().cloned())
        .is_some_and(|pointer| {
            crate::kernel::eval::may_be_a_new_block(pointer.address(), entry.memory())
        })
}

struct Search<'a> {
    entry: &'a ExecutionState,
    escaped: &'a BTreeSet<BindingName>,
    /// Pointer locals the body declares, and its steps that give a pointer.
    declared: BTreeSet<BindingName>,
    pointer_steps: BTreeSet<u32>,
}

impl Search<'_> {
    fn note_pointers(&mut self, statement: &ProgramStatement) {
        crate::instrumentation::record_deterministic_work(1);
        match statement {
            ProgramStatement::Declare {
                name, program_type, ..
            } if program_type.is_pointer() => {
                self.declared.insert(name.binding().clone());
            }
            ProgramStatement::CallResult {
                call, result_type, ..
            } if result_type.is_some_and(ProgramType::is_pointer) => {
                self.pointer_steps.insert(*call);
            }
            ProgramStatement::StepValue {
                steps, value_type, ..
            } if value_type.is_some_and(ProgramType::is_pointer) => {
                self.pointer_steps.extend(steps);
            }
            _ => for_each_statement_child(statement, |child| self.note_pointers(child)),
        }
    }

    fn memory_hides_one(&self) -> bool {
        self.entry.memory().may_have_an_unnamed_new_block()
    }

    /// Whether a statement of `statement` can take a pointer to a new block
    /// from where the entry has it.
    fn moves_one(&self, statement: &ProgramStatement) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        match statement {
            ProgramStatement::CopyAggregate { .. } => true,
            ProgramStatement::InitializeScalarArray { source, .. } => {
                self.memory_hides_one() || self.gives_one(source)
            }
            ProgramStatement::Store { value, .. }
            | ProgramStatement::TypedStore { value, .. }
            | ProgramStatement::Assign {
                expression: value, ..
            }
            | ProgramStatement::Declare {
                initializer: Some(value),
                ..
            }
            | ProgramStatement::Update { operand: value, .. }
            | ProgramStatement::StepValue {
                expression: value, ..
            } => self.gives_one(value),
            ProgramStatement::CreateClosure { captures, .. } => {
                captures.iter().any(|value| self.gives_one(value))
            }
            ProgramStatement::CallConstruct { arguments, .. }
            | ProgramStatement::Call { arguments, .. }
            | ProgramStatement::CallResult { arguments, .. } => {
                self.memory_hides_one() || arguments.iter().any(|value| self.gives_one(value))
            }
            _ => any_statement_child(statement, |child| self.moves_one(child)),
        }
    }

    /// Whether `expression` reads a pointer to a new block, or a byte of one,
    /// from where the entry has it. An integer made a pointer may have been one.
    fn gives_one(&self, expression: &ProgramExpression) -> bool {
        use ProgramExpression::*;
        crate::instrumentation::record_deterministic_work(1);
        let entry = self.entry;
        let holds_one = |ty: Option<ProgramType>| {
            self.memory_hides_one()
                && ty.is_none_or(|ty| !matches!(ty.checked_byte_width(), Some(2 | 4)))
        };
        let pointee =
            |pointer| crate::kernel::eval::program_expression_pointee_type(entry, pointer);
        match expression {
            Variable(name) => {
                return holds_one_at_entry(name, entry)
                    || self.memory_hides_one()
                        && (self.escaped.contains(name)
                            || entry.locals.is_global_object(name)
                            || entry.locals.binding(name).is_none() && name.static_id().is_some());
            }
            Value(value) => {
                return value.pointer().is_some_and(|pointer| {
                    crate::kernel::eval::may_be_a_new_block(pointer.address(), entry.memory())
                });
            }
            TypedLoad { value_type, .. } => return holds_one(Some(*value_type)),
            Load(pointer) => return holds_one(pointee(pointer)),
            Index(pointer, _) if holds_one(pointee(pointer)) => return true,
            AddressOf(target) | CheckedObjectAddress(_, target) => {
                return match &**target {
                    Variable(name) if entry.locals.get(name).is_some() => false,
                    Load(pointer) | TypedLoad { pointer, .. } => self.gives_one(pointer),
                    target => self.gives_one(target),
                };
            }
            Cast {
                expression: value,
                target_type,
                ..
            } if target_type.is_pointer() && !self.is_pointer(value) => return true,
            LessThan(..) | LessEqual(..) | GreaterThan(..) | GreaterEqual(..) | Equal(..)
            | NotEqual(..) | Not(_) | And(..) | Or(..) => return false,
            _ => {}
        }
        let mut found = false;
        crate::kernel::program_expression::for_each_child(expression, |child| {
            found = found || self.gives_one(child);
        });
        found
    }

    /// Whether a value cast to a pointer is a constant, or a pointer as its form
    /// says.
    fn is_pointer(&self, value: &ProgramExpression) -> bool {
        use ProgramExpression::*;
        is_no_object_constant(value)
            || crate::kernel::eval::program_expression_pointee_type(self.entry, value).is_some()
            || match value {
                Variable(name) => {
                    self.declared.contains(name)
                        || self
                            .entry
                            .locals()
                            .get(name)
                            .is_some_and(|value| value.pointer().is_some())
                }
                StepResult { step, .. } => self.pointer_steps.contains(step),
                Cast { target_type, .. }
                | TypedLoad {
                    value_type: target_type,
                    ..
                } => target_type.is_pointer(),
                Add(left, right) => self.is_pointer(left) || self.is_pointer(right),
                Subtract(pointer, _)
                | Index(pointer, _)
                | PointerOffsetBytes { pointer, .. }
                | Subobject { pointer, .. } => self.is_pointer(pointer),
                AddressOf(_)
                | CheckedObjectAddress(..)
                | StringLiteral(_)
                | FunctionAddress(_)
                | SliceData(_) => true,
                _ => false,
            }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/new_blocks_moved.rs");
}
