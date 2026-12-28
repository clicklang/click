//! Where a loop body may put a pointer to a block that is new at its entry.
//!
//! A loop head knows a local the body assigns, and a cell the body writes,
//! only as an unknown value. That value may be to a new block when the body
//! can carry such a pointer there: from a local that holds one, or from memory
//! that may hide one. Values are followed by the names and memory they pass
//! through, in any order, so a pass of the loop may use what an earlier one
//! left.

use super::*;
use std::collections::BTreeMap;

/// Where the pointer may be, besides where it was at entry.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct NewBlockFlow {
    /// In memory, through a store, a copy or a call.
    pub(super) stored: bool,
    /// In these pointer locals, which the body assigns.
    pub(super) assigned: BTreeSet<BindingName>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Place {
    Name(BindingName),
    /// The result of an evaluation step of the body.
    Step(u32),
    /// Memory the body wrote.
    Stored,
    /// Memory as the body reads it.
    Memory,
    /// A value nothing here traces: taken to be such a pointer.
    Unknown,
    /// A block the body makes.
    Made,
}

struct Flows<'a> {
    entry: &'a ExecutionState,
    escaped: &'a BTreeSet<BindingName>,
    environment: Option<&'a ExecutionEnvironment>,
    /// The body stores a value that may be one byte of a pointer.
    moves_bytes: bool,
    /// Pointer locals the body declares, and its steps that give a pointer.
    declared: BTreeSet<BindingName>,
    pointer_steps: BTreeSet<u32>,
    edges: BTreeMap<Place, Vec<Place>>,
    assigned: BTreeSet<BindingName>,
}

/// Follows the pointers `entry` holds to new blocks through `body`. Two walks
/// of the body and two of the places it names.
pub(super) fn new_block_flow(
    body: &ProgramStatement,
    entry: &ExecutionState,
    escaped: &BTreeSet<BindingName>,
    environment: Option<&ExecutionEnvironment>,
) -> NewBlockFlow {
    if !entry.memory().has_a_new_block() {
        return NewBlockFlow::default();
    }
    let mut flows = Flows {
        entry,
        escaped,
        environment,
        moves_bytes: false,
        declared: BTreeSet::new(),
        pointer_steps: BTreeSet::new(),
        edges: BTreeMap::new(),
        assigned: BTreeSet::new(),
    };
    flows.note_bytes_and_declarations(body);
    flows.edge(Place::Stored, Place::Memory);
    for name in escaped {
        flows.name_is_memory(name);
    }
    flows.statement(body);
    // Writes to memory make the head forget these as well.
    if statement_may_write_memory(entry, body) {
        for name in escaped {
            if entry
                .locals
                .get(name)
                .is_some_and(|value| value.pointer().is_some())
            {
                flows.overwrites(name);
            }
        }
    }
    let mut sources = vec![Place::Unknown];
    if entry.memory().may_have_an_unnamed_new_block() {
        sources.push(Place::Memory);
    }
    sources.extend(flows.names_holding_a_new_block());
    let kept = flows.reached(sources.clone());
    let assigned = flows
        .assigned
        .iter()
        .filter(|name| kept.contains(&Place::Name((*name).clone())))
        .cloned()
        .collect();
    // A block the body makes is no block of the entry, but memory it is put in
    // may hold it as the next pass starts.
    sources.push(Place::Made);
    NewBlockFlow {
        stored: flows.reached(sources).contains(&Place::Stored),
        assigned,
    }
}

impl Flows<'_> {
    fn edge(&mut self, from: Place, to: Place) {
        crate::instrumentation::record_deterministic_work(1);
        self.edges.entry(from).or_default().push(to);
    }

    /// The places `sources` flow to, themselves included.
    fn reached(&self, sources: Vec<Place>) -> BTreeSet<Place> {
        let mut reached = BTreeSet::new();
        let mut pending = sources;
        while let Some(place) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if !reached.contains(&place) {
                pending.extend(self.edges.get(&place).into_iter().flatten().cloned());
                reached.insert(place);
            }
        }
        reached
    }

    /// The locals the body reads that may be to a new block at entry.
    fn names_holding_a_new_block(&self) -> Vec<Place> {
        let memory = self.entry.memory();
        let holds = |name: &BindingName| {
            crate::instrumentation::record_deterministic_work(1);
            self.entry
                .locals()
                .get(name)
                .and_then(|value| value.pointer().cloned())
                .is_some_and(|pointer| {
                    crate::kernel::eval::may_be_a_new_block(pointer.address(), memory)
                })
        };
        let mut names = self.assigned.clone();
        names.extend(self.edges.keys().filter_map(|place| match place {
            Place::Name(name) => Some(name.clone()),
            _ => None,
        }));
        names
            .into_iter()
            .filter(|name| holds(name))
            .map(Place::Name)
            .collect()
    }

    fn name_is_memory(&mut self, name: &BindingName) {
        self.edge(Place::Name(name.clone()), Place::Memory);
        self.edge(Place::Memory, Place::Name(name.clone()));
    }

    fn is_global(&self, name: &BindingName) -> bool {
        self.entry.locals.is_global_object(name)
            || self.entry.locals.binding(name).is_none() && name.static_id().is_some()
    }

    /// Whether a value of this type can carry a pointer, or a byte of one that
    /// the body puts together again. C reads a pointer's bytes only through a
    /// character type.
    fn carries(&self, value_type: Option<ProgramType>) -> bool {
        self.moves_bytes
            || value_type.is_none_or(|ty| {
                ty.is_pointer() || !matches!(ty.checked_byte_width(), Some(1 | 2 | 4))
            })
    }

    fn stored_type(&self, pointer: &ProgramExpression) -> Option<ProgramType> {
        crate::kernel::eval::program_expression_pointee_type(self.entry, pointer)
    }

    fn note_bytes_and_declarations(&mut self, statement: &ProgramStatement) {
        crate::instrumentation::record_deterministic_work(1);
        let stored = match statement {
            ProgramStatement::Store { pointer, value } => Some((self.stored_type(pointer), value)),
            ProgramStatement::TypedStore {
                value_type, value, ..
            } => Some((Some(*value_type), value)),
            ProgramStatement::Declare {
                name, program_type, ..
            } => {
                if program_type.is_pointer() {
                    self.declared.insert(name.binding().clone());
                }
                None
            }
            ProgramStatement::CallResult {
                call, result_type, ..
            } => {
                if result_type.is_some_and(ProgramType::is_pointer) {
                    self.pointer_steps.insert(*call);
                }
                None
            }
            ProgramStatement::StepValue {
                steps, value_type, ..
            } => {
                if value_type.is_some_and(ProgramType::is_pointer) {
                    self.pointer_steps.extend(steps);
                }
                None
            }
            _ => None,
        };
        if let Some((value_type, value)) = stored {
            self.moves_bytes |= !is_no_object_constant(value)
                && value_type.is_none_or(|ty| ty.checked_byte_width() == Some(1));
        }
        for_each_statement_child(statement, |child| self.note_bytes_and_declarations(child));
    }

    fn statement(&mut self, statement: &ProgramStatement) {
        crate::instrumentation::record_deterministic_work(1);
        match statement {
            ProgramStatement::CopyAggregate { .. } => self.edge(Place::Unknown, Place::Stored),
            ProgramStatement::InitializeScalarArray {
                source,
                element_type,
                ..
            } => {
                if self.carries(Some(*element_type)) {
                    self.edge(Place::Memory, Place::Stored);
                    self.value(source, &Place::Stored);
                }
            }
            ProgramStatement::Store { pointer, value } => {
                if self.carries(self.stored_type(pointer)) {
                    self.value(value, &Place::Stored);
                }
            }
            ProgramStatement::TypedStore {
                value, value_type, ..
            } => {
                if self.carries(Some(*value_type)) {
                    self.value(value, &Place::Stored);
                }
            }
            ProgramStatement::Assign {
                name,
                expression,
                prior_result,
                ..
            } => {
                self.assign(name, expression);
                if let Some(step) = prior_result {
                    self.edge(Place::Name(name.clone()), Place::Step(*step));
                }
            }
            ProgramStatement::Declare {
                name,
                initializer: Some(value),
                ..
            } => self.assign(name.binding(), value),
            ProgramStatement::Update {
                target, operand, ..
            } => match target {
                ProgramExpression::Variable(name) => self.assign(name, operand),
                _ => self.value(operand, &Place::Stored),
            },
            ProgramStatement::CallConstruct {
                target, arguments, ..
            } => self.call(arguments, &Place::Name(target.clone())),
            ProgramStatement::Call { arguments, .. } => self.call(arguments, &Place::Stored),
            ProgramStatement::CallResult {
                call, arguments, ..
            } => {
                self.call(arguments, &Place::Step(*call));
                if statement_may_make_a_block(statement, self.environment) {
                    self.edge(Place::Made, Place::Step(*call));
                }
            }
            ProgramStatement::CreateClosure { step, captures, .. } => {
                for capture in captures {
                    self.value(capture, &Place::Step(*step));
                }
            }
            ProgramStatement::StepValue {
                steps, expression, ..
            } => {
                for step in steps {
                    self.value(expression, &Place::Step(*step));
                }
            }
            ProgramStatement::HeapAllocate { target, .. } => {
                self.edge(Place::Made, Place::Name(target.clone()));
                self.overwrites(target);
            }
            _ => for_each_statement_child(statement, |child| self.statement(child)),
        }
    }

    /// A call may put what it is given, and what it finds in memory, in memory
    /// or in its result.
    fn call(&mut self, arguments: &[ProgramExpression], result: &Place) {
        self.edge(Place::Memory, Place::Stored);
        for argument in arguments {
            self.value(argument, &Place::Stored);
        }
        self.edge(Place::Stored, result.clone());
    }

    fn assign(&mut self, name: &BindingName, value: &ProgramExpression) {
        let assigned_type = match self.entry.locals.binding(name) {
            Some(
                LocalBinding::Object { program_type, .. }
                | LocalBinding::UninitializedObject { program_type, .. }
                | LocalBinding::GlobalObject { program_type, .. },
            ) => Some(*program_type),
            _ => None,
        };
        if self.carries(assigned_type) {
            self.value(value, &Place::Name(name.clone()));
            if self.escaped.contains(name) || self.is_global(name) {
                self.value(value, &Place::Stored);
            }
        }
        if assigned_type.is_some_and(ProgramType::is_pointer) {
            self.overwrites(name);
        }
    }

    /// The head forgets what this local of the entry held.
    fn overwrites(&mut self, name: &BindingName) {
        let is_global = self.is_global(name);
        if self.entry.locals.binding(name).is_some() && !is_global {
            self.assigned.insert(name.clone());
        }
    }

    /// Adds what the value of `expression` may be a pointer from to `to`.
    fn value(&mut self, expression: &ProgramExpression, to: &Place) {
        use ProgramExpression::*;
        crate::instrumentation::record_deterministic_work(1);
        match expression {
            Variable(name) => {
                if self.is_global(name) {
                    self.edge(Place::Memory, to.clone());
                }
                self.edge(Place::Name(name.clone()), to.clone());
            }
            StepResult { step, .. } => self.edge(Place::Step(*step), to.clone()),
            Value(value) => {
                let memory = self.entry.memory();
                if value.pointer().is_some_and(|pointer| {
                    crate::kernel::eval::may_be_a_new_block(pointer.address(), memory)
                }) {
                    self.edge(Place::Unknown, to.clone());
                }
            }
            TypedLoad { value_type, .. } => {
                if self.carries(Some(*value_type)) {
                    self.edge(Place::Memory, to.clone());
                }
            }
            Load(pointer) => {
                if self.carries(self.stored_type(pointer)) {
                    self.edge(Place::Memory, to.clone());
                }
            }
            Index(pointer, _) => {
                if self.carries(self.stored_type(pointer)) {
                    self.edge(Place::Memory, to.clone());
                }
                self.value(pointer, to);
            }
            AddressOf(target) | CheckedObjectAddress(_, target) => self.address(target, to),
            Ternary {
                then_branch,
                else_branch,
                ..
            } => {
                self.value(then_branch, to);
                self.value(else_branch, to);
            }
            Cast {
                expression,
                target_type,
                ..
            } => {
                if target_type.is_pointer() && !self.is_traced_pointer(expression) {
                    self.edge(Place::Unknown, to.clone());
                }
                self.value(expression, to);
            }
            // Truth values, lengths and classes are no part of a pointer.
            LessThan(..)
            | LessEqual(..)
            | GreaterThan(..)
            | GreaterEqual(..)
            | Equal(..)
            | NotEqual(..)
            | Not(_)
            | And(..)
            | Or(..)
            | EnumIs { .. }
            | SliceLength(_)
            | FloatClassification { .. } => {}
            _ => crate::kernel::program_expression::for_each_child(expression, |child| {
                self.value(child, to)
            }),
        }
    }

    /// The address of an object is a pointer into the block its place is
    /// reached by.
    fn address(&mut self, target: &ProgramExpression, to: &Place) {
        use ProgramExpression::*;
        match target {
            // A variable's own storage is no new block, but a record's or an
            // array's name may already stand for its address.
            Variable(name) if self.entry.locals.get(name).is_some() => {}
            Load(pointer) | TypedLoad { pointer, .. } => self.value(pointer, to),
            _ => self.value(target, to),
        }
    }

    /// Whether the cast value is a constant, or a pointer whose source the
    /// names in it say. An integer may have been made from any pointer.
    fn is_traced_pointer(&self, expression: &ProgramExpression) -> bool {
        is_no_object_constant(expression)
            || self.stored_type(expression).is_some()
            || match expression {
                ProgramExpression::Variable(name) => {
                    self.declared.contains(name)
                        || self
                            .entry
                            .locals()
                            .get(name)
                            .is_some_and(|value| value.pointer().is_some())
                }
                ProgramExpression::StepResult { step, .. } => self.pointer_steps.contains(step),
                ProgramExpression::Cast { target_type, .. }
                | ProgramExpression::TypedLoad {
                    value_type: target_type,
                    ..
                } => target_type.is_pointer(),
                ProgramExpression::Add(left, right) => {
                    self.is_traced_pointer(left) || self.is_traced_pointer(right)
                }
                ProgramExpression::Subtract(pointer, _)
                | ProgramExpression::Index(pointer, _)
                | ProgramExpression::PointerOffsetBytes { pointer, .. }
                | ProgramExpression::Subobject { pointer, .. } => self.is_traced_pointer(pointer),
                ProgramExpression::AddressOf(_)
                | ProgramExpression::CheckedObjectAddress(..)
                | ProgramExpression::StringLiteral(_)
                | ProgramExpression::FunctionAddress(_)
                | ProgramExpression::SliceData(_) => true,
                ProgramExpression::Ternary {
                    then_branch,
                    else_branch,
                    ..
                } => self.is_traced_pointer(then_branch) && self.is_traced_pointer(else_branch),
                _ => false,
            }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/new_block_flow.rs");
}
