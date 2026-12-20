//! Checked pointer return types and origins of pure results.
//! Nominal return declarations are checked against their bodies before the
//! environment is used. Calls, including recursive calls, use that interface;
//! untyped and generic returns retain body-derived origin information.

use super::*;
use crate::kernel::PurePointerResult;
use crate::kernel::effective_type::{CAccessClass, CPointeeBase, CStructClass};
use std::sync::Arc;

type Origins = Option<Arc<PurePointerResult>>;

fn nominal_return_class(definition: &ClickFunctionDefinition) -> Option<&CAccessClass> {
    definition.return_object_class().filter(|class| {
        matches!(
            class,
            CAccessClass::Struct(_)
                | CAccessClass::Pointer {
                    base: CPointeeBase::Struct(_),
                    ..
                }
        )
    })
}

impl ClickType {
    pub(super) fn from_object_pointer_class(
        interface_type: InterfaceType,
        class: &CAccessClass,
    ) -> Self {
        let tag = match class {
            CAccessClass::Struct(class) if interface_type == InterfaceType::Int32Pointer => {
                class.tag()
            }
            CAccessClass::Pointer {
                base: CPointeeBase::Struct(class),
                depth: 1,
            } if interface_type == InterfaceType::Int32PointerPointer => class.tag(),
            _ => return Self::Program(interface_type),
        };
        Self::CObjectPointer {
            interface_type,
            struct_name: tag.to_string(),
        }
    }

    pub(super) fn pointer_object_class(&self) -> Option<CAccessClass> {
        match self {
            Self::CObjectPointer {
                interface_type,
                struct_name,
            } => struct_pointer_class(*interface_type, struct_name),
            _ => None,
        }
    }
}

impl ClickFunctionDefinition {
    pub(super) fn return_type_with_object_class(&self) -> ClickType {
        match (
            self.return_type().interface_type(),
            self.return_object_class(),
        ) {
            (Some(interface_type), Some(class)) => {
                ClickType::from_object_pointer_class(interface_type, class)
            }
            _ => self.return_type().clone(),
        }
    }
}

impl FunctionParameter {
    pub(super) fn click_type_with_object_class(&self) -> ClickType {
        match self.pointer_object_class() {
            Some(class) => ClickType::from_object_pointer_class(self.interface_type(), &class),
            None => self.click_type().clone(),
        }
    }

    pub(super) fn pointer_object_class(&self) -> Option<CAccessClass> {
        struct_pointer_class(self.click_type().interface_type()?, self.struct_name()?)
    }
}

fn struct_pointer_class(interface_type: InterfaceType, name: &str) -> Option<CAccessClass> {
    let pointee = interface_type.pointee_type()?;
    let class = CStructClass::opaque(name.to_string());
    Some(if pointee.is_pointer() {
        CAccessClass::Pointer {
            base: CPointeeBase::Struct(class),
            depth: 1,
        }
    } else {
        CAccessClass::Struct(class)
    })
}

impl AlgebraicFieldType {
    pub(super) fn pointer_object_class(&self) -> Option<CAccessClass> {
        let Self::C {
            interface_type,
            struct_name: Some(name),
            ..
        } = self
        else {
            return None;
        };
        struct_pointer_class(*interface_type, name)
    }
}

fn null_origins() -> Arc<PurePointerResult> {
    Arc::new(PurePointerResult {
        classes: BTreeSet::new(),
        arguments: BTreeSet::new(),
    })
}

fn merge(into: &mut PurePointerResult, other: &PurePointerResult) {
    into.classes.extend(other.classes.iter().cloned());
    into.arguments.extend(other.arguments.iter().copied());
}

struct Analysis<'a> {
    functions: BTreeMap<&'a str, &'a ClickFunctionDefinition>,
    models: BTreeMap<&'a str, &'a AlgebraicTypeDefinition>,
    results: BTreeMap<String, Origins>,
    active: BTreeSet<String>,
    expressions: BTreeMap<usize, Origins>,
}

#[cfg(test)]
fn pointer_result_types(
    definitions: &[ClickFunctionDefinition],
    models: &[AlgebraicTypeDefinition],
) -> (BTreeMap<String, Origins>, Option<(String, String)>) {
    analyze_pointer_results(definitions, models, definitions.iter())
}

/// Calls need the origins of every visible function. Only the module that
/// declares a function checks that its body respects those interfaces.
pub(super) fn analyze_pointer_results<'a>(
    definitions: &[ClickFunctionDefinition],
    models: &[AlgebraicTypeDefinition],
    mut check_bodies: impl Iterator<Item = &'a ClickFunctionDefinition>,
) -> (BTreeMap<String, Origins>, Option<(String, String)>) {
    let mut analysis = Analysis {
        functions: definitions.iter().map(|d| (d.name(), d)).collect(),
        models: models.iter().map(|d| (d.name(), d)).collect(),
        results: BTreeMap::new(),
        active: BTreeSet::new(),
        expressions: BTreeMap::new(),
    };
    for definition in definitions {
        analysis.function(definition.name());
    }
    let error = check_bodies.find_map(|local| {
        // Check the same syntax nodes inference memoized, even when the
        // visible file is a linked copy of the declaration.
        let definition = analysis.functions[local.name()];
        analysis
            .check_definition(definition)
            .err()
            .map(|error| (definition.name().to_string(), error))
    });
    (analysis.results, error)
}

impl Analysis<'_> {
    fn function(&mut self, name: &str) -> Origins {
        let name = generic_instance_source_name(name);
        if let Some(result) = self.results.get(name) {
            return result.clone();
        }
        let definition = *self.functions.get(name)?;
        if let Some(class) = nominal_return_class(definition) {
            // Recursive calls may assume the declared interface while checking
            // its implementation, just as they assume the parameter types.
            // Its owner checks the body before publishing the declaration.
            // Termination is checked independently.
            let result = Some(Arc::new(PurePointerResult {
                classes: BTreeSet::from([class.clone()]),
                arguments: BTreeSet::new(),
            }));
            self.results.insert(name.to_string(), result.clone());
            return result;
        }
        // A library primitive operation has no body to derive an origin from.
        let body = definition.body()?;
        if !(matches!(definition.return_type(), ClickType::Program(ty) | ClickType::CObjectPointer { interface_type: ty, .. } if ty.is_object_pointer())
            || matches!(definition.return_type(), ClickType::Parameter(_)))
            || !self.active.insert(name.to_string())
        {
            return None;
        }
        let mut bindings = definition
            .parameters()
            .iter()
            .enumerate()
            .map(|(index, parameter)| {
                let origin =
                    (matches!(parameter.click_type(), ClickType::Program(ty) | ClickType::CObjectPointer { interface_type: ty, .. } if ty.is_object_pointer())
                        || matches!(parameter.click_type(), ClickType::Parameter(_)))
                    .then(|| {
                        Arc::new(PurePointerResult {
                            classes: BTreeSet::new(),
                            arguments: BTreeSet::from([index]),
                        })
                    });
                (parameter.name().to_string(), origin)
            })
            .collect();
        let result = self.expression(body, &mut bindings);
        self.active.remove(name);
        self.results.insert(name.to_string(), result.clone());
        result
    }

    fn program_expression(
        expression: &ProgramExpression,
        bindings: &BinderMap<Origins>,
    ) -> Origins {
        match expression {
            ProgramExpression::Variable(name) => name.named_in(bindings).cloned().flatten(),
            ProgramExpression::Value(literal_value)
                if let Some(p) = literal_value.value().pointer()
                    && p.is_null() =>
            {
                Some(null_origins())
            }
            ProgramExpression::Value(bits)
                if bits.int32_word().and_then(|word| word.word32_constant()) == Some(0) =>
            {
                Some(null_origins())
            }
            ProgramExpression::Cast {
                expression,
                target_type,
                ..
            } if target_type.is_pointer() => Self::program_expression(expression, bindings),
            _ => None,
        }
    }

    fn expression(
        &mut self,
        expression: &SyntaxTerm,
        bindings: &mut BinderMap<Origins>,
    ) -> Origins {
        // One lexical context per source expression. Reusing the origin when
        // validating enclosing calls avoids revisiting nested argument trees.
        let key = expression as *const SyntaxTerm as usize;
        if let Some(origin) = self.expressions.get(&key) {
            return origin.clone();
        }
        crate::instrumentation::record_deterministic_work(1);
        let result = self.expression_inner(expression, bindings);
        self.expressions.insert(key, result.clone());
        result
    }

    fn expression_inner(
        &mut self,
        expression: &SyntaxTerm,
        bindings: &mut BinderMap<Origins>,
    ) -> Origins {
        match expression {
            SyntaxTerm::IntegerLiteral(value) if value == "0" => Some(null_origins()),
            SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
                bindings.get(name).cloned().flatten()
            }
            SyntaxTerm::ProgramExpression(expression) => {
                Self::program_expression(expression, bindings)
            }
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::Cast(CastShape { target_type, .. }),
            } if target_type.is_object_pointer() => self.expression(operand, bindings),
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut result = (*self.expression(then_branch, bindings)?).clone();
                merge(
                    &mut result,
                    self.expression(else_branch, bindings)?.as_ref(),
                );
                Some(Arc::new(result))
            }
            SyntaxTerm::Let {
                name, value, body, ..
            } => {
                let value = self.expression(value, bindings);
                let previous = bindings.insert(name.clone(), value);
                let result = self.expression(body, bindings);
                restore(bindings, name, previous);
                result
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => {
                let mut result = (*null_origins()).clone();
                for arm in arms {
                    let model = *self.models.get(arm.type_name.as_str())?;
                    let variant = model.variants().iter().find(|v| v.name() == arm.variant)?;
                    if variant.fields().len() != arm.bindings.len() {
                        return None;
                    }
                    let mut previous = Vec::new();
                    for (name, field) in arm.bindings.iter().zip(variant.fields()) {
                        let origin = field.pointer_object_class().map(|class| {
                            Arc::new(PurePointerResult {
                                classes: BTreeSet::from([class]),
                                arguments: BTreeSet::new(),
                            })
                        });
                        previous.push((name, bindings.insert(name.clone(), origin)));
                    }
                    let origin = self.expression(&arm.body, bindings);
                    for (name, previous) in previous.into_iter().rev() {
                        restore(bindings, name, previous);
                    }
                    merge(&mut result, origin?.as_ref());
                }
                (!arms.is_empty()).then(|| Arc::new(result))
            }
            SyntaxTerm::Call { name, arguments } => {
                let callee = self.function(name)?;
                let mut result = PurePointerResult {
                    classes: callee.classes.clone(),
                    arguments: BTreeSet::new(),
                };
                for index in &callee.arguments {
                    merge(
                        &mut result,
                        self.expression(arguments.get(*index)?, bindings)?.as_ref(),
                    );
                }
                Some(Arc::new(result))
            }
            _ => None,
        }
    }
}

fn restore(bindings: &mut BinderMap<Origins>, name: &SurfaceBinder, previous: Option<Origins>) {
    if let Some(previous) = previous {
        bindings.insert(name, previous);
    } else {
        bindings.remove(name);
    }
}

impl Analysis<'_> {
    fn check_definition(&mut self, definition: &ClickFunctionDefinition) -> Result<(), String> {
        let mut bindings = definition
            .parameters()
            .iter()
            .enumerate()
            .map(|(index, parameter)| {
                let origin =
                    (matches!(parameter.click_type(), ClickType::Program(ty) | ClickType::CObjectPointer { interface_type: ty, .. } if ty.is_object_pointer())
                        || matches!(parameter.click_type(), ClickType::Parameter(_)))
                    .then(|| {
                        Arc::new(PurePointerResult {
                            classes: BTreeSet::new(),
                            arguments: BTreeSet::from([index]),
                        })
                    });
                (parameter.name().to_string(), origin)
            })
            .collect();
        let Some(body) = definition.body() else {
            return Ok(());
        };
        self.check_expression(body, &mut bindings, definition)?;
        if let Some(class) = nominal_return_class(definition) {
            self.require_class(body, class, &mut bindings, definition, "return value")?;
        }
        Ok(())
    }

    fn require_class(
        &mut self,
        expression: &SyntaxTerm,
        class: &CAccessClass,
        bindings: &mut BinderMap<Origins>,
        definition: &ClickFunctionDefinition,
        place: &str,
    ) -> Result<(), String> {
        let valid = self
            .expression(expression, bindings)
            .is_some_and(|origins| {
                origins.classes.iter().all(|origin| origin == class)
                    && origins.arguments.iter().all(|index| {
                        definition
                            .parameters()
                            .get(*index)
                            .and_then(FunctionParameter::pointer_object_class)
                            .as_ref()
                            == Some(class)
                    })
            });
        if valid {
            Ok(())
        } else {
            Err(format!(
                "function `{}` {place} requires original object class `{class}` or null",
                definition.name()
            ))
        }
    }

    fn check_expression(
        &mut self,
        expression: &SyntaxTerm,
        bindings: &mut BinderMap<Origins>,
        definition: &ClickFunctionDefinition,
    ) -> Result<(), String> {
        crate::instrumentation::record_deterministic_work(1);
        match expression {
            SyntaxTerm::IntegerContext(value) => {
                self.check_expression(value, bindings, definition)?;
            }

            SyntaxTerm::Proposition(proposition) => {
                self.check_proposition(proposition, bindings, definition)?
            }
            SyntaxTerm::Resource(_) => {}
            SyntaxTerm::Lambda { body, .. } => self.check_expression(body, bindings, definition)?,
            SyntaxTerm::Apply {
                function,
                arguments,
            } => {
                self.check_expression(function, bindings, definition)?;
                for argument in arguments {
                    self.check_expression(argument, bindings, definition)?;
                }
            }

            SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments,
            } => {
                if let Some(model) = self.models.get(algebraic_type.name.as_str()).copied()
                    && let Some(schema) = model.variants().iter().find(|v| v.name() == variant)
                {
                    for (index, (field, argument)) in
                        schema.fields().iter().zip(arguments).enumerate()
                    {
                        if let Some(class) = field.pointer_object_class() {
                            self.require_class(
                                argument,
                                &class,
                                bindings,
                                definition,
                                &format!(
                                    "constructor `{}::{variant}` argument {index}",
                                    model.name()
                                ),
                            )?;
                        }
                    }
                }
                for argument in arguments {
                    self.check_expression(argument, bindings, definition)?;
                }
            }
            SyntaxTerm::MethodCall {
                receiver,
                arguments,
                ..
            } => {
                self.check_expression(receiver, bindings, definition)?;
                for argument in arguments {
                    self.check_expression(argument, bindings, definition)?;
                }
            }
            SyntaxTerm::Call { name, arguments } => {
                if let Some(callee) = self
                    .functions
                    .get(generic_instance_source_name(name))
                    .copied()
                {
                    for (parameter, argument) in callee.parameters().iter().zip(arguments) {
                        if let Some(class) = parameter.pointer_object_class() {
                            self.require_class(
                                argument,
                                &class,
                                bindings,
                                definition,
                                &format!("call `{name}` parameter `{}`", parameter.name()),
                            )?;
                        }
                    }
                }
                for argument in arguments {
                    self.check_expression(argument, bindings, definition)?;
                }
            }
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                self.check_expression(scrutinee, bindings, definition)?;
                for arm in arms {
                    let fields = self
                        .models
                        .get(arm.type_name.as_str())
                        .and_then(|model| model.variants().iter().find(|v| v.name() == arm.variant))
                        .map(|variant| variant.fields())
                        .unwrap_or_default();
                    let mut previous = Vec::new();
                    for (index, name) in arm.bindings.iter().enumerate() {
                        let origin = fields
                            .get(index)
                            .and_then(AlgebraicFieldType::pointer_object_class)
                            .map(|class| {
                                Arc::new(PurePointerResult {
                                    classes: BTreeSet::from([class]),
                                    arguments: BTreeSet::new(),
                                })
                            });
                        previous.push((name, bindings.insert(name.clone(), origin)));
                    }
                    let checked = self.check_expression(&arm.body, bindings, definition);
                    for (name, previous) in previous.into_iter().rev() {
                        restore(bindings, name, previous);
                    }
                    checked?;
                }
            }
            SyntaxTerm::Let {
                name, value, body, ..
            } => {
                self.check_expression(value, bindings, definition)?;
                let origin = self.expression(value, bindings);
                let previous = bindings.insert(name.clone(), origin);
                let checked = self.check_expression(body, bindings, definition);
                restore(bindings, name, previous);
                checked?;
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.check_proposition(condition, bindings, definition)?;
                self.check_expression(then_branch, bindings, definition)?;
                self.check_expression(else_branch, bindings, definition)?;
            }
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                for value in [start, end, initial] {
                    self.check_expression(value, bindings, definition)?;
                }
                // The accumulator may change at every iteration: the initial
                // pointer's origin alone cannot give its body's origin.
                let old_accumulator = bindings.insert(accumulator.clone(), None);
                let old_item = bindings.insert(item.clone(), None);
                let checked = self.check_expression(body, bindings, definition);
                restore(bindings, item, old_item);
                restore(bindings, accumulator, old_accumulator);
                checked?;
            }
            SyntaxTerm::CUnary { operand: inner, .. }
            | SyntaxTerm::MemoryLoad { pointer: inner, .. }
            | SyntaxTerm::Negate(inner)
            | SyntaxTerm::BitwiseNot(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            }
            | SyntaxTerm::Field { base: inner, .. } => {
                self.check_expression(inner, bindings, definition)?;
            }
            binary_contract_expression!(left, right) | SyntaxTerm::SequenceConcat(left, right) => {
                self.check_expression(left, bindings, definition)?;
                self.check_expression(right, bindings, definition)?;
            }
            SyntaxTerm::SequenceLiteral(values) => {
                for value in values {
                    self.check_expression(value, bindings, definition)?;
                }
            }
            SyntaxTerm::ArrayIndex { base, indexes, .. } => {
                self.check_expression(base, bindings, definition)?;
                for index in indexes {
                    self.check_expression(index, bindings, definition)?;
                }
            }
            SyntaxTerm::ResourceCount(resource) => {
                if let ResourceClause::Declared { arguments, .. } = resource.as_ref() {
                    for argument in arguments {
                        self.check_expression(argument, bindings, definition)?;
                    }
                }
            }
            SyntaxTerm::IntegerLiteral(_)
            | SyntaxTerm::QualifiedC { .. }
            | SyntaxTerm::ResourceField(_)
            | SyntaxTerm::ResourceWildcard
            | SyntaxTerm::AlgebraicVariable { .. }
            | SyntaxTerm::Binding(_)
            | SyntaxTerm::ProgramBinding(_)
            | SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionAllocation(_)
            | SyntaxTerm::RegionParameter { .. }
            | SyntaxTerm::ProgramExpression(_) => {}
        }
        Ok(())
    }

    fn check_proposition(
        &mut self,
        proposition: &SyntaxProposition,
        bindings: &mut BinderMap<Origins>,
        definition: &ClickFunctionDefinition,
    ) -> Result<(), String> {
        match proposition {
            SyntaxProposition::Value(expression) => {
                self.check_expression(expression, bindings, definition)?;
            }
            SyntaxProposition::Comparison { left, right, .. } => {
                self.check_expression(left, bindings, definition)?;
                self.check_expression(right, bindings, definition)?;
            }
            SyntaxProposition::FloatClassification { expression, .. }
            | SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => {
                self.check_expression(expression, bindings, definition)?;
            }
            SyntaxProposition::PredicateCall { arguments, .. } => {
                for argument in arguments {
                    self.check_expression(argument, bindings, definition)?;
                }
            }
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                self.check_proposition(left, bindings, definition)?;
                self.check_proposition(right, bindings, definition)?;
            }
            SyntaxProposition::Not(body)
            | SyntaxProposition::At {
                proposition: body, ..
            } => {
                self.check_proposition(body, bindings, definition)?;
            }
            SyntaxProposition::ForAll { name, body, .. }
            | SyntaxProposition::Exists { name, body, .. } => {
                let previous = bindings.insert(name.clone(), None);
                let checked = self.check_proposition(body, bindings, definition);
                restore(bindings, name, previous);
                checked?;
            }
            SyntaxProposition::RangeAll {
                start,
                end,
                item,
                body,
                ..
            }
            | SyntaxProposition::RangeAny {
                start,
                end,
                item,
                body,
                ..
            } => {
                self.check_expression(start, bindings, definition)?;
                self.check_expression(end, bindings, definition)?;
                let previous = bindings.insert(item.clone(), None);
                let checked = self.check_proposition(body, bindings, definition);
                restore(bindings, item, previous);
                checked?;
            }
            // These query resources; their arguments cannot return a value
            // into the enclosing function's result or lexical bindings.
            SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. } => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
