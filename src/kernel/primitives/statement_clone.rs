//! Clone statement trees without recursing through nested branch bodies.

use super::{ProgramStatement, SwitchCase};

impl Clone for ProgramStatement {
    fn clone(&self) -> Self {
        let mut result = Self::Skip;
        let mut pending = vec![(self, &mut result)];
        while let Some((source, target)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            *target = source.clone_shell();
            match (source, target) {
                (
                    Self::If {
                        then_branch,
                        else_branch,
                        ..
                    },
                    Self::If {
                        then_branch: then_target,
                        else_branch: else_target,
                        ..
                    },
                ) => {
                    pending.push((else_branch, else_target));
                    pending.push((then_branch, then_target));
                }
                (Self::Loop { body: step, .. }, Self::Loop { body: target, .. }) => {
                    pending.push((step, target));
                }
                (
                    Self::TryCatchInt32 {
                        try_body, handler, ..
                    },
                    Self::TryCatchInt32 {
                        try_body: try_target,
                        handler: handler_target,
                        ..
                    },
                ) => {
                    pending.push((handler, handler_target));
                    pending.push((try_body, try_target));
                }
                (
                    Self::UnwindCleanup { body, cleanup },
                    Self::UnwindCleanup {
                        body: body_target,
                        cleanup: cleanup_target,
                    },
                ) => {
                    pending.push((cleanup, cleanup_target));
                    pending.push((body, body_target));
                }
                (Self::Switch { cases, .. }, Self::Switch { cases: targets, .. }) => {
                    for (case, target) in cases.iter().zip(targets) {
                        pending.push((&case.body, &mut target.body));
                    }
                }
                _ => {}
            }
        }
        result
    }
}

impl ProgramStatement {
    // Sequence roots are persistent. Only the directly boxed children need
    // placeholders for the visitor; all other fields retain ordinary clone
    // semantics, including source origin, loop contracts and call data.
    fn clone_shell(&self) -> Self {
        match self {
            Self::Skip => Self::Skip,
            Self::BuiltinConstantP { step } => Self::BuiltinConstantP { step: *step },
            Self::ThrowOpaque(payload) => Self::ThrowOpaque(*payload),
            Self::Break => Self::Break,
            Self::Continue => Self::Continue,
            Self::Goto {
                target,
                exited_locals,
            } => Self::Goto {
                target: *target,
                exited_locals: exited_locals.clone(),
            },

            Self::Declare {
                initializer,
                name,
                program_type,
                volatile,
                pointee_volatile,
                constant,
                pointee_constant,
                zero_fill,
                declared_class,
            } => Self::Declare {
                initializer: initializer.clone(),
                name: name.clone(),
                program_type: *program_type,
                volatile: *volatile,
                pointee_volatile: *pointee_volatile,
                constant: *constant,
                pointee_constant: *pointee_constant,
                zero_fill: zero_fill.clone(),
                declared_class: declared_class.clone(),
            },
            Self::DeclareAggregate {
                name,
                layout,
                kind,
                declared_class,
            } => Self::DeclareAggregate {
                name: name.clone(),
                layout: layout.clone(),
                kind: *kind,
                declared_class: declared_class.clone(),
            },
            Self::CopyAggregate {
                target,
                source,
                layout,
            } => Self::CopyAggregate {
                target: target.clone(),
                source: source.clone(),
                layout: layout.clone(),
            },
            Self::InitializeScalarArray {
                target,
                source,
                element_type,
                count,
                copy,
                fresh,
            } => Self::InitializeScalarArray {
                target: target.clone(),
                source: source.clone(),
                element_type: *element_type,
                count: *count,
                copy: *copy,
                fresh: *fresh,
            },
            Self::Assign {
                name,
                expression,
                source,
                prior_result,
            } => Self::Assign {
                name: name.clone(),
                expression: expression.clone(),
                source: source.clone(),
                prior_result: *prior_result,
            },
            Self::CallConstruct {
                target,
                function_name,
                arguments,
            } => Self::CallConstruct {
                target: target.clone(),
                function_name: function_name.clone(),
                arguments: arguments.clone(),
            },
            Self::Call {
                function_name,
                arguments,
                callee,
                dispatch,
                reference_binding,
            } => Self::Call {
                function_name: function_name.clone(),
                arguments: arguments.clone(),
                callee: callee.clone(),
                dispatch: *dispatch,
                reference_binding: reference_binding.clone(),
            },
            Self::CallResult {
                aggregate_layout,
                call,
                function_name,
                arguments,
                result_type,
                result_aggregate_layout,
                result_pointee_constant,
                allocated_object,
                dispatch,
                callee,
                ..
            } => Self::CallResult {
                aggregate_layout: aggregate_layout.clone(),
                call: *call,
                function_name: function_name.clone(),
                arguments: arguments.clone(),
                result_type: *result_type,
                result_aggregate_layout: result_aggregate_layout.clone(),
                result_pointee_constant: *result_pointee_constant,
                allocated_object: allocated_object.clone(),
                dispatch: *dispatch,
                callee: callee.clone(),
            },
            Self::HeapAllocate {
                target,
                bytes,
                zeroed,
                object_type,
                ends_program_on_failure,
            } => Self::HeapAllocate {
                target: target.clone(),
                bytes: bytes.clone(),
                zeroed: *zeroed,
                object_type: object_type.clone(),
                ends_program_on_failure: *ends_program_on_failure,
            },
            Self::HeapFree { pointer } => Self::HeapFree {
                pointer: pointer.clone(),
            },
            Self::AssertSeparate {
                left,
                right,
                access_types,
                label,
            } => Self::AssertSeparate {
                left: left.clone(),
                right: right.clone(),
                access_types: *access_types,
                label: label.clone(),
            },
            Self::Assert {
                condition,
                exact,
                label,
            } => Self::Assert {
                condition: condition.clone(),
                exact: *exact,
                label: label.clone(),
            },
            Self::CreateClosure {
                step,
                closure,
                captures,
                source,
            } => Self::CreateClosure {
                step: *step,
                closure: closure.clone(),
                captures: captures.clone(),
                source: source.clone(),
            },
            Self::StepValue {
                aggregate_layout,
                steps,
                expression,
                value_type,
                pointee_constant,
                ..
            } => Self::StepValue {
                aggregate_layout: aggregate_layout.clone(),
                steps: steps.clone(),
                expression: expression.clone(),
                value_type: *value_type,
                pointee_constant: *pointee_constant,
            },
            Self::LoopTest {
                aggregate_steps,
                condition,
                ..
            } => Self::LoopTest {
                aggregate_steps: aggregate_steps.clone(),
                condition: condition.clone(),
            },
            Self::Seq(value) => Self::Seq(value.clone()),
            Self::Return(value) => Self::Return(value.clone()),
            Self::Throw(value) => Self::Throw(value.clone()),
            Self::TryCatchInt32 {
                try_body: _,
                binding,
                handler: _,
            } => Self::TryCatchInt32 {
                try_body: Box::new(Self::Skip),
                binding: binding.clone(),
                handler: Box::new(Self::Skip),
            },
            Self::UnwindCleanup { .. } => Self::UnwindCleanup {
                body: Box::new(Self::Skip),
                cleanup: Box::new(Self::Skip),
            },
            Self::Store { pointer, value } => Self::Store {
                pointer: pointer.clone(),
                value: value.clone(),
            },
            Self::TypedStore {
                pointer,
                value,
                value_type,
                access_class,
                volatile,
                pointee_constant,
                source,
            } => Self::TypedStore {
                pointer: pointer.clone(),
                value: value.clone(),
                value_type: *value_type,
                access_class: access_class.clone(),
                volatile: *volatile,
                pointee_constant: *pointee_constant,
                source: source.clone(),
            },
            Self::Update {
                target,
                operator,
                operand,
            } => Self::Update {
                target: target.clone(),
                operator: *operator,
                operand: operand.clone(),
            },
            Self::If {
                condition,
                then_branch: _,
                else_branch: _,
            } => Self::If {
                condition: condition.clone(),
                then_branch: Box::new(Self::Skip),
                else_branch: Box::new(Self::Skip),
            },
            Self::Loop {
                test,
                update,
                invariant,
                invariant_checks,
                effect_checks,
                resource_specs,
                ranking_measures,
                structural_measure,
                backedge_target,
                natural_exit_target,
                body: _,
            } => Self::Loop {
                test: test.clone(),
                update: update.clone(),
                invariant: invariant.clone(),
                invariant_checks: invariant_checks.clone(),
                effect_checks: effect_checks.clone(),
                resource_specs: resource_specs.clone(),
                ranking_measures: ranking_measures.clone(),
                structural_measure: structural_measure.clone(),
                backedge_target: *backedge_target,
                natural_exit_target: *natural_exit_target,
                body: Box::new(Self::Skip),
            },
            Self::Switch { expression, cases } => Self::Switch {
                expression: expression.clone(),
                cases: cases
                    .iter()
                    .map(|case| SwitchCase {
                        value: case.value,
                        body: Box::new(Self::Skip),
                    })
                    .collect(),
            },
            Self::DeclareStatic { names } => Self::DeclareStatic {
                names: names.clone(),
            },
            Self::EndAutomaticLifetimes { names, steps } => Self::EndAutomaticLifetimes {
                steps: steps.clone(),
                names: names.clone(),
            },
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/primitives/statement_clone.rs");
}
