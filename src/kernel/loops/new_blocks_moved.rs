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
    /// Only in these cells, as integers that may be parts of one.
    pub(super) parts: Vec<MemoryRange>,
    /// In these pointer locals, which the body changes.
    pub(super) assigned: BTreeSet<BindingName>,
}

/// Looks at each statement and expression of `body` a fixed number of times. A
/// block the body makes and keeps is the caller's to count.
pub(super) fn new_blocks_moved(
    body: &ProgramStatement,
    entry: &ExecutionState,
    escaped: &BTreeSet<BindingName>,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<NewBlocksMoved> {
    if !entry.memory().has_a_new_block() {
        return Ok(NewBlocksMoved::default());
    }
    let mut search = Search {
        entry,
        escaped,
        in_parts: false,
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
    let changed = assigned.clone();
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
    // An integer may be part of one, and storing its parts stores it. No
    // pointer local is written in parts.
    search.in_parts = true;
    let mut stored = moves && statement_may_store_a_pointer(body, entry, escaped, false);
    let mut parts = Vec::new();
    if !stored
        && statement_may_store_a_pointer(body, entry, escaped, true)
        && search.moves_one(body)
        && !search.collect_part_cells(body, &changed, assumptions, budget, &mut parts)?
    {
        stored = true;
        parts.clear();
    }
    Ok(NewBlocksMoved {
        stored,
        parts,
        assigned,
    })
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
    /// Whether to look for the integers that may be part of one instead.
    in_parts: bool,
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
            // A part put back in its own cell moves nowhere.
            ProgramStatement::Store { pointer, value }
            | ProgramStatement::TypedStore { pointer, value, .. }
                if self.in_parts =>
            {
                self.gives_part(value, pointer)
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
                && ty.is_none_or(|ty| match self.in_parts {
                    true => !ty.is_pointer(),
                    false => !matches!(ty.checked_byte_width(), Some(2 | 4)),
                })
        };
        let pointee =
            |pointer| crate::kernel::eval::program_expression_pointee_type(entry, pointer);
        match expression {
            Variable(name) if self.in_parts => {
                // What the body itself gives a local is looked at there.
                return match entry.locals.get(name) {
                    Some(value) => value.pointer().is_none() && !value.is_a_constant_or_parameter(),
                    // A pointer is looked for as one, not as parts of one.
                    None => match entry.locals.binding(name) {
                        Some(
                            LocalBinding::GlobalObject { program_type, .. }
                            | LocalBinding::Object { program_type, .. }
                            | LocalBinding::UninitializedObject { program_type, .. },
                        ) => !program_type.is_pointer(),
                        Some(_) => true,
                        None => name.static_id().is_some(),
                    },
                };
            }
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

    /// [`Self::gives_one`] for the value stored at `cell`, whose own reads of
    /// that cell do not count.
    fn gives_part(&self, value: &ProgramExpression, cell: &ProgramExpression) -> bool {
        use ProgramExpression::*;
        crate::instrumentation::record_deterministic_work(1);
        match value {
            Load(pointer) | TypedLoad { pointer, .. } if **pointer == *cell => false,
            Index(array, index) if matches!(cell, Add(base, by) if (base, by) == (array, index)) => {
                false
            }
            BitwiseXor(left, right)
            | BitwiseAnd(left, right)
            | BitwiseOr(left, right)
            | Add(left, right)
            | Subtract(left, right) => self.gives_part(left, cell) || self.gives_part(right, cell),
            Cast { expression, .. } => self.gives_part(expression, cell),
            _ => self.gives_one(value),
        }
    }

    /// The cells where `statement` stores integers that are no constants, each
    /// the same in every pass. False when one of them is not such a cell.
    fn collect_part_cells(
        &self,
        statement: &ProgramStatement,
        changed: &BTreeSet<BindingName>,
        assumptions: &PureFactContext,
        budget: &mut ExecutionBudget,
        cells: &mut Vec<MemoryRange>,
    ) -> ExecutionResult<bool> {
        crate::instrumentation::record_deterministic_work(1);
        let has_children = any_statement_child(statement, |_| true);
        if !has_children
            && !statement_may_store_a_pointer(statement, self.entry, self.escaped, true)
        {
            return Ok(true);
        }
        let entry = self.entry;
        let pointee =
            |pointer| crate::kernel::eval::program_expression_pointee_type(entry, pointer);
        let (pointer, stored) = match statement {
            ProgramStatement::Store { pointer, .. } => (pointer, pointee(pointer)),
            ProgramStatement::TypedStore {
                pointer,
                value_type,
                ..
            } => (pointer, Some(*value_type)),
            ProgramStatement::Update { target, .. } => match target {
                ProgramExpression::Load(pointer) => (&**pointer, pointee(pointer)),
                ProgramExpression::TypedLoad {
                    pointer,
                    value_type,
                    ..
                } => (&**pointer, Some(*value_type)),
                _ => return Ok(false),
            },
            ProgramStatement::Assign { name, .. } => {
                return Ok(match entry.locals.binding(name) {
                    Some(
                        LocalBinding::GlobalObject {
                            program_type, slot, ..
                        }
                        | LocalBinding::Object {
                            program_type, slot, ..
                        }
                        | LocalBinding::UninitializedObject {
                            program_type, slot, ..
                        },
                    ) => {
                        cells.push(MemoryRange::access(slot.clone(), *program_type));
                        true
                    }
                    _ => false,
                });
            }
            ProgramStatement::CopyAggregate { .. }
            | ProgramStatement::InitializeScalarArray { .. }
            | ProgramStatement::CreateClosure { .. }
            | ProgramStatement::CallConstruct { .. }
            | ProgramStatement::Call { .. }
            | ProgramStatement::CallResult { .. } => return Ok(false),
            _ => {
                let mut placed = Ok(true);
                for_each_statement_child(statement, |child| {
                    if let Ok(true) = placed {
                        placed =
                            self.collect_part_cells(child, changed, assumptions, budget, cells);
                    }
                });
                return placed;
            }
        };
        let Some(stored) = stored.filter(|_| same_in_every_pass(pointer, changed)) else {
            return Ok(false);
        };
        let paths = crate::kernel::eval::evaluate_program_expression_paths(
            entry,
            pointer,
            assumptions,
            budget,
        )?;
        let [path] = &paths[..] else {
            return Ok(false);
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            return Ok(false);
        };
        let Some(pointer) = value.pointer() else {
            return Ok(false);
        };
        cells.push(MemoryRange::access(pointer.address().clone(), stored));
        Ok(true)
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

/// Whether `pointer` names one address in every pass of a loop that changes the
/// locals `changed`: it reads no memory and none of them.
///
/// A store at a changing index has no such address, and the range owned at its
/// base does not bound it: beside `a[0..4]` a fold may own `a[4..8]`, which the
/// body can open.
fn same_in_every_pass(pointer: &ProgramExpression, changed: &BTreeSet<BindingName>) -> bool {
    use ProgramExpression::*;
    crate::instrumentation::record_deterministic_work(1);
    match pointer {
        Value(_) => true,
        Variable(name) => !changed.contains(name) && name.static_id().is_none(),
        AddressOf(target) | CheckedObjectAddress(_, target) => match &**target {
            Variable(_) => true,
            Load(pointer) | TypedLoad { pointer, .. } => same_in_every_pass(pointer, changed),
            Index(pointer, index) => {
                same_in_every_pass(pointer, changed) && same_in_every_pass(index, changed)
            }
            _ => false,
        },
        PointerOffsetBytes { pointer, .. } | Subobject { pointer, .. } => {
            same_in_every_pass(pointer, changed)
        }
        Cast { expression, .. } => same_in_every_pass(expression, changed),
        // The address of an array member, which reads nothing.
        TypedLoad {
            pointer,
            value_type: ProgramType::Array(..),
            ..
        } => same_in_every_pass(pointer, changed),
        Add(left, right) | Subtract(left, right) => {
            same_in_every_pass(left, changed) && same_in_every_pass(right, changed)
        }
        _ => false,
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/new_blocks_moved.rs");
}
