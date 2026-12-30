//! A transfer can name the type of a previous input without naming an
//! occurrence of that type. Concrete projections expand to ordinary clauses.
//! The selected runtime supplies the remaining projections at a call.
use super::*;
use crate::kernel::{
    DependentTransfer, ResourceBinder, ResourceTransferRole, TransferSource,
    thread_runtime::{ThreadRuntimeBinding, runtime_binder_ids},
};
use crate::languages::c::thread_runtime as runtime;
use std::sync::OnceLock;

type Declarations = BTreeMap<String, BTreeMap<String, CalleeResourceBinder>>;

struct RuntimeInterface {
    binders: Declarations,
    binding: ThreadRuntimeBinding,
}

/// A child whose type is determined entirely by the parent's declared
/// parameters. It neither exposes a folded field nor identifies a particular
/// child occurrence. Argument positions are resolved at the definition.
pub(super) struct ChildProjection {
    family: String,
    arguments: Box<[usize]>,
}

impl ChildProjection {
    fn instantiate(&self, actuals: &[SyntaxTerm]) -> Option<ResourceClause> {
        let arguments = self
            .arguments
            .iter()
            .map(|index| {
                crate::instrumentation::record_deterministic_work(1);
                actuals.get(*index).cloned()
            })
            .collect::<Option<_>>()?;
        Some(ResourceClause::Declared {
            type_schema: None,
            resource_type_arguments: Vec::new(),
            resource_arguments: Vec::new(),
            access: ResourceAccessMode::Own,
            kind: ResourceKind::Token,
            name: self.family.clone(),
            arguments,
            parameter_types: Vec::new(),
        })
    }
}

fn runtime_interface() -> Result<&'static RuntimeInterface, ClickError> {
    static INTERFACE: OnceLock<Result<RuntimeInterface, String>> = OnceLock::new();
    INTERFACE
        .get_or_init(|| load_interface(runtime::INTERFACE).map_err(|error| error.to_string()))
        .as_ref()
        .map_err(|error| ClickError::new(error.clone()))
}

pub(in crate::surface) fn runtime_binding() -> Result<ThreadRuntimeBinding, ClickError> {
    Ok(runtime_interface()?.binding.clone())
}

impl FunctionBlock {
    pub(in crate::surface) fn apply_dependent_transfers(
        &self,
        function: ProgramFunction,
    ) -> Result<ProgramFunction, ClickError> {
        let transfers = &self.dependent_transfers;
        let runtime = if transfers.iter().any(|t| t.source.is_invocation()) {
            Some(&runtime_interface()?.binding)
        } else {
            None
        };
        function
            .with_dependent_transfers(transfers, runtime)
            .map_err(|message| {
                ClickError::new(message)
                    .at_declaration(self.signature().name())
                    .with_proof_refusal(ProofRefusal::Contract)
            })
    }
}

fn load_interface(source: &str) -> Result<RuntimeInterface, ClickError> {
    let header = runtime::declarations().map_err(|error| ClickError::new(error.to_string()))?;
    let mut parser = Parser::with_program_layouts_and_catalog(
        source,
        ProgramLayouts {
            c_typedefs: header.head_typedefs,
            struct_layouts: header.structs.into_iter().collect(),
            union_layouts: header.unions.into_iter().collect(),
            ..Default::default()
        },
        Some(&crate::source::SourceContainer::new(
            runtime::INTERFACE_PATH,
            0,
        )),
        None,
        &ObjectModels::default(),
    )?;
    parser.resource_ids = runtime_binder_ids();
    parser.deferred_types = true;
    // This built-in interface is a complete library. Its declarations
    // depend only on the header above and the built-in resource families.
    let mut interface = parser.parse_file_items(&[])?;
    interface.thread_runtime = runtime::CThreadRuntime::ModeledPthread;
    let file = validation::expand_library_resource_clauses(interface)?;
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let definitions = SpecDefinitions::without_structs(&predicates, &functions);
    let resources = ResourceEnvironment::new(&[]);
    let mut binding = runtime::ModeledPthreadBinding::builtin().kernel_binding();
    for block in file.function_blocks() {
        let signature = block.signature();
        let name = signature.name();
        let prototype = header
            .function_declarations
            .get(name)
            .ok_or_else(|| ClickError::new(format!("missing runtime prototype for `{name}`")))?;
        if !block.is_external()
            || signature.return_type() != prototype.return_type()
            || signature.parameters().len() != prototype.parameters().len()
            || signature
                .parameters()
                .iter()
                .zip(prototype.parameters())
                .any(|(p, actual)| {
                    p.interface_type() != actual.interface_type()
                        || p.pointee_is_constant() != actual.pointee_is_constant()
                })
        {
            return Err(ClickError::new(format!(
                "runtime contract for `{name}` must match its prototype"
            )));
        }
        let function = verification::external_c_function(block);
        let (inputs, outputs) =
            verification::function_resource_summary(block, &function, definitions, &resources)?;
        let program = function.to_kernel_function();
        let result = signature.return_type().to_kernel_type();
        let entry = ExecutionState::new();
        let lower = |proposition, result| {
            lowering::elaborate_contract_proposition(
                ParameterBinding::new(function.parameters(), &[]),
                &entry,
                proposition,
                definitions,
                function.global_declarations(),
                result,
            )
        };
        let requires = block
            .requires()
            .iter()
            .filter_map(Requirement::proposition)
            .map(|p| lower(p, None))
            .collect::<Result<Vec<_>, _>>()?;
        let ensures = block
            .ensures()
            .iter()
            .filter_map(|e| match e.ensure() {
                Ensure::Proposition(p) => Some(lower(p, Some(result))),
                Ensure::Resource(_) => None,
            })
            .collect::<Result<Vec<_>, _>>()?;
        let function = program
            .with_resource_summary(inputs, outputs)
            .with_contract(requires, ensures, vec![], vec![], false);
        binding
            .declare(
                name,
                function.contract_interface().clone(),
                block.dependent_transfers.clone(),
            )
            .map_err(|err| ClickError::new(format!("{name}: {err}")))?;
    }
    for operation in runtime::PthreadOperation::all() {
        use runtime::PthreadName;
        if binding.interface(operation.name()).is_none() {
            return Err(ClickError::new(format!(
                "missing declaration of `{}`",
                operation.name()
            )));
        }
    }
    Ok(RuntimeInterface {
        binders: parser.callee_resource_binders,
        binding,
    })
}

impl Parser {
    pub(super) fn import_runtime_contracts(
        &mut self,
        selected: runtime::CThreadRuntime,
    ) -> Result<(), ClickError> {
        if selected == runtime::CThreadRuntime::None {
            return Ok(());
        }
        if self.deferred_types {
            return Err(self.error("a runtime interface cannot select a runtime"));
        }
        self.has_thread_contracts = true;
        self.callee_resource_binders
            .extend(runtime_interface()?.binders.clone());
        self.callee_resource_binders
            .entry(runtime::ATOMIC_INIT_NAME.to_owned())
            .or_default()
            .insert(
                "payload".into(),
                CalleeResourceBinder {
                    identity: ResourceBinder::Instance(runtime::atomic_init_payload()),
                    family: None,
                    resource: None,
                    transfer: None,
                    parameter_names: vec!["object".into(), "value".into()],
                    kind: CalleeResourceBinderKind::Type,
                },
            );
        Ok(())
    }

    /// Index only unconditional children with direct parameter arguments.
    /// A field, witness or variant can vary between two instances of the
    /// same parent type, so none may choose an associated resource type.
    pub(super) fn record_child_projections(
        &mut self,
        family: &str,
        parameters: &[FunctionParameter],
        body: &CompositeResourceBody,
    ) {
        if body.has_conditional_body()
            || self
                .declared_resource_child_slots
                .get(family)
                .is_none_or(BTreeMap::is_empty)
        {
            return;
        }
        let indices = parameters
            .iter()
            .enumerate()
            .map(|(i, p)| (p.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        for clause in body.contains() {
            let ResourceClause::Named { binding, resource } = clause else {
                continue;
            };
            let ResourceClause::Declared {
                name,
                arguments,
                resource_arguments,
                resource_type_arguments,
                access: ResourceAccessMode::Own,
                ..
            } = resource.as_ref()
            else {
                continue;
            };
            if binding.unnamed
                || !resource_arguments.is_empty()
                || !resource_type_arguments.is_empty()
            {
                continue;
            }
            let Some(arguments) = arguments
                .iter()
                .map(|arg| {
                    let name = match arg {
                        SyntaxTerm::Binding(n)
                        | SyntaxTerm::ProgramBinding(n)
                        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::BindingName::Named(n),
                        )) => n,
                        _ => return None,
                    };
                    indices.get(name.as_str()).copied()
                })
                .collect::<Option<Box<[_]>>>()
            else {
                continue;
            };
            self.child_projections
                .entry(family.to_owned())
                .or_default()
                .insert(
                    binding.name.clone(),
                    ChildProjection {
                        family: name.clone(),
                        arguments,
                    },
                );
        }
    }

    fn projection(&mut self) -> Result<(String, Option<String>), ClickError> {
        self.expect_ident_spelling("type_of")?;
        self.expect(Token::LParen)?;
        let input = self.expect_resource_binder("resource input")?;
        let association = if self.peek() == Some(&Token::Dot) {
            self.position += 1;
            Some(self.expect_ident("associated resource type")?)
        } else {
            None
        };
        self.expect(Token::RParen)?;
        Ok((input, association))
    }

    fn associated_type(&self, resource: &ResourceClause, slot: &str) -> Option<ResourceClause> {
        let ResourceClause::Declared {
            name, arguments, ..
        } = resource
        else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        if slot == "payload"
            && let Some(payload) = payload_type(resource)
        {
            return Some(payload.clone());
        }
        self.child_projections
            .get(name)?
            .get(slot)?
            .instantiate(arguments)
    }

    /// A projected concrete clause takes the input's family and arguments.
    /// The outer declaration supplies an independent instance ID.
    pub(super) fn project_input_type(&mut self) -> Result<ResourceClause, ClickError> {
        let (input, association) = self.projection()?;
        let Some(ResourceClause::Named { resource, .. }) = self.entry_resource_targets.get(&input)
        else {
            return Err(self.error(format!(
                "type_of requires an earlier resource input `{input}`"
            )));
        };
        let mut projected = if let Some(association) = association {
            self.associated_type(resource, &association)
                .ok_or_else(|| {
                    self.error(format!(
                        "resource input `{input}` has no fixed associated type `{association}`"
                    ))
                })?
        } else {
            *resource.clone()
        };
        // Capture only the type arguments. A new instance's observations
        // and ownership still come from the clause's own (possibly post)
        // state. In particular a pointer loaded at entry can change later.
        match &mut projected {
            ResourceClause::Declared { arguments, .. } => {
                for argument in arguments {
                    if !matches!(argument, SyntaxTerm::Old(_)) {
                        *argument = SyntaxTerm::Old(Box::new(argument.clone()));
                    }
                }
            }
            ResourceClause::OwnMemory(segment) => segment.state = ContractSegmentState::Old,
            _ => return Err(self.error("type_of requires one named owned assertion")),
        }
        Ok(projected)
    }

    /// Only the suspended invocation needs a deferred application. An
    /// existing completion is parsed like any other owned resource.
    fn parse_suspension(
        &mut self,
        signature: &FunctionSignature,
    ) -> Result<TransferSource, ClickError> {
        use crate::kernel::DeferredWorker;
        let index = |name: &str| signature.parameters().iter().position(|p| p.name == name);
        self.expect_ident_spelling("completion")?;
        self.expect(Token::LParen)?;
        self.expect(Token::Star)?;
        let target = self.expect_ident("handle parameter")?;
        let slot =
            index(&target).ok_or_else(|| self.error("completion needs a handle parameter"))?;
        self.expect(Token::Comma)?;
        let worker = self.expect_ident("worker")?;
        let worker = match index(&worker) {
            Some(i) => DeferredWorker::Parameter(i),
            None => DeferredWorker::Direct(worker),
        };
        self.expect(Token::LParen)?;
        let argument = self.expect_ident("worker argument")?;
        let argument = index(&argument)
            .ok_or_else(|| self.error("completion needs a worker argument parameter"))?;
        self.expect(Token::RParen)?;
        self.expect(Token::RParen)?;
        Ok(TransferSource::Suspend {
            slot,
            worker,
            argument,
        })
    }

    /// Resolve the complete transfer at its declaration. A projection
    /// depends on its input ID, independent of the binder's spelling.
    pub(super) fn parse_dependent_transfer(
        &mut self,
        signature: &FunctionSignature,
        condition: Option<&SyntaxProposition>,
    ) -> Result<bool, ClickError> {
        let callee = signature.name();
        let [
            Token::Ident(keyword),
            _,
            Token::Colon,
            Token::Ident(family),
            ..,
        ] = &self.tokens[self.position..]
        else {
            return Ok(false);
        };
        let completion = keyword == "produces"
            && family == "completion"
            && (self.deferred_types || self.has_thread_contracts);
        if !completion
            && (condition.is_some() || !matches!(family.as_str(), "type_of" | "optional"))
        {
            return Ok(false);
        }
        if !self.deferred_types
            && self
                .symbols
                .declares(names::DeclarationKind::Resource, family)
        {
            return Ok(false);
        }
        let role = match keyword.as_str() {
            "consumes" => ResourceTransferRole::Consume,
            "produces" => ResourceTransferRole::Produce,
            _ => return Ok(false),
        };
        let start = self.position;
        self.position += 1;
        let name = self.expect_resource_binder("resource binder")?;
        self.expect(Token::Colon)?;
        let optional = self.peek_ident() == Some("optional");
        if optional && !self.deferred_types {
            self.position = start;
            return Ok(false);
        }
        if optional {
            self.position += 1;
            self.expect(Token::LParen)?;
        }
        let source = if completion {
            if !condition.is_some_and(zero_result) {
                return Err(self.error("a completion is produced only under `if result == 0`"));
            }
            self.parse_suspension(signature)?
        } else if optional && self.peek_ident() == Some("Resource") {
            self.expect_ident_spelling("Resource")?;
            if role != ResourceTransferRole::Consume {
                return Err(self.error("an optional deposit is an input"));
            }
            TransferSource::Supplied
        } else {
            let (input, association) = self.projection()?;
            let payload = association.as_deref() == Some("payload");
            if !self.deferred_types {
                // Concrete types expand through the ordinary clause parser.
                // Only a unary permission carries an abstract payload.
                let abstract_input = payload && self.entry_resource_targets.get(&input)
                    .is_some_and(|r| matches!(r, ResourceClause::Named { resource, .. }
                        if matches!(resource.as_ref(), ResourceClause::Declared {name, resource_type_arguments, ..}
                            if name == "mutex_use" && resource_type_arguments.is_empty())));
                if !abstract_input {
                    self.position = start;
                    return Ok(false);
                }
            }
            let entry = self
                .callee_resource_binders
                .get(callee)
                .and_then(|bindings| bindings.get(&input))
                .filter(|entry| entry.kind == CalleeResourceBinderKind::Supplied)
                .ok_or_else(|| self.error("type_of requires an earlier input"))?;
            if !payload || !matches!(entry.family.as_deref(), Some("mutex_use" | "mutex_live")) {
                return Err(self.error("input does not declare this association"));
            }
            TransferSource::Payload(entry.identity)
        };
        if optional {
            self.expect(Token::RParen)?;
        }
        self.expect(Token::Semicolon)?;
        if self.names.resource_bindings.contains_key(&name)
            || self.names.contains(NameKind::ContractBinding, &name)
        {
            return Err(self.error("duplicate resource transfer"));
        }
        self.names
            .set_scoped(NameKind::ContractBinding, &name, true);
        let identity = if completion {
            ResourceBinder::Authority(self.resource_ids.authority())
        } else {
            ResourceBinder::Instance(self.resource_ids.instance())
        };
        let entry = CalleeResourceBinder {
            identity,
            family: completion.then(|| "completion".to_string()),
            resource: None,
            parameter_names: vec![],
            kind: if role == ResourceTransferRole::Produce {
                CalleeResourceBinderKind::Produced
            } else {
                CalleeResourceBinderKind::Supplied
            },
            transfer: Some(DependentTransfer {
                name: name.clone(),
                identity,
                role,
                source,
                optional,
            }),
        };
        if self
            .callee_resource_binders
            .entry(callee.to_owned())
            .or_default()
            .insert(name, entry)
            .is_some()
        {
            return Err(self.error("duplicate resource transfer"));
        }
        Ok(true)
    }

    /// Only recover the caller's syntax for further proof steps. The
    /// actual resource and all observations come from the kernel transition.
    pub(super) fn instantiate_transfer_types(
        &self,
        declarations: &mut BTreeMap<String, CalleeResourceBinder>,
        supplied: &[CallBinderBinding],
    ) -> Result<(), ClickError> {
        // A deposited assertion supplies the associated type on the
        // resulting lifetime. Keep its syntax for typing future calls only.
        let supplied = supplied
            .iter()
            .map(|b| (b.binder_identity, b))
            .collect::<BTreeMap<_, _>>();
        let actual = |id: ResourceBinder| {
            let argument = supplied.get(&id)?;
            let ResourceClause::Named { resource, .. } =
                self.names.resource_targets.get(&argument.instance)?
            else {
                return None;
            };
            Some(resource.as_ref())
        };
        let deposit = declarations.values().find_map(|entry| {
            let dep = entry.transfer.as_ref()?;
            (dep.source == TransferSource::Supplied).then(|| actual(entry.identity))?
        });
        for (name, entry) in declarations {
            if entry.kind == CalleeResourceBinderKind::Produced
                && entry.family.as_deref() == Some("mutex_live")
                && let Some(resource) = deposit
                && let Some(ResourceClause::Named {
                    resource: output, ..
                }) = &mut entry.resource
                && let ResourceClause::Declared {
                    resource_type_arguments,
                    ..
                } = output.as_mut()
            {
                resource_type_arguments.push(resource.clone());
            }
            let Some(DependentTransfer {
                source: TransferSource::Payload(input),
                ..
            }) = &entry.transfer
            else {
                continue;
            };
            let Some(resource) = actual(*input) else {
                continue;
            };
            let Some(
                payload @ ResourceClause::Declared {
                    name: family,
                    type_schema,
                    ..
                },
            ) = payload_type(resource)
            else {
                // An opaque permission carries any payload with the guard.
                // The empty assertion also has no separately named transfer.
                entry.transfer.as_mut().unwrap().optional = true;
                continue;
            };
            // Compare the selected instance in the checked transition.
            // It can report both fully instantiated types and use equality
            // evidence for the arguments.
            entry.family = Some(family.clone());
            entry.resource = Some(ResourceClause::Named {
                binding: ResourceInstanceBinding {
                    shared: false,
                    unnamed: false,
                    name: name.clone(),
                    identity: entry.identity,
                    children: vec![],
                    schema: type_schema.clone(),
                    fields: None,
                    fold_fields: None,
                    child_bindings: None,
                    from_call: false,
                },
                resource: Box::new(payload.clone()),
            });
        }
        Ok(())
    }
}

/// The ordinary contract parser already owns the conditional block. Only
/// equality to zero selects the branch that establishes an invocation.
fn zero_result(condition: &SyntaxProposition) -> bool {
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = condition
    else {
        return false;
    };
    let is_result = |term: &SyntaxTerm| match term {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => name == "result",
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => name.is_named("result"),
        _ => false,
    };
    (is_result(left) && contract_literal_number(right) == Some(0))
        || (is_result(right) && contract_literal_number(left) == Some(0))
}

fn payload_type(resource: &ResourceClause) -> Option<&ResourceClause> {
    let ResourceClause::Declared {
        resource_type_arguments,
        ..
    } = resource
    else {
        return None;
    };
    let [payload] = resource_type_arguments.as_slice() else {
        return None;
    };
    Some(payload)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/transfers.rs");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        ResourceFamily,
        ResourceTransferRole::{Borrow, Consume, Produce},
    };
    use runtime::{
        MutexOperation::{Destroy, Init, Lock, Unlock},
        PthreadName,
    };

    #[test]
    fn declarations_link_resource_types_by_id_and_preserve_the_input_permission() {
        let setups = validation::library_setup_count();
        let interface = runtime_interface().unwrap();
        let rebuilt = load_interface(runtime::INTERFACE).unwrap();
        assert_eq!(validation::library_setup_count(), setups);
        assert_eq!(interface.binding, rebuilt.binding);
        let mut ids = BTreeSet::from([runtime::atomic_init_payload().variable()]);
        for (op, roles) in [
            (
                Init,
                vec![
                    (ResourceFamily::Memory, Consume),
                    (ResourceFamily::MutexLive, Produce),
                ],
            ),
            (
                Destroy,
                vec![
                    (ResourceFamily::MutexLive, Consume),
                    (ResourceFamily::Memory, Produce),
                ],
            ),
            (
                Lock,
                vec![
                    (ResourceFamily::MutexUse, Borrow),
                    (ResourceFamily::MutexGuard, Produce),
                ],
            ),
            (
                Unlock,
                vec![
                    (ResourceFamily::MutexUse, Borrow),
                    (ResourceFamily::MutexGuard, Consume),
                ],
            ),
        ] {
            let contract = interface.binding.interface(op.name()).unwrap();
            assert!(!contract.opaque_contract_supported());
            assert_eq!(
                contract
                    .named_transfers()
                    .map(|s| (s.family(), s.role()))
                    .collect::<Vec<_>>(),
                roles
            );
            for s in contract.named_transfers() {
                let id = s.binding_identity().unwrap();
                assert!(ids.insert(id.variable()));
                assert_eq!(
                    interface.binders[op.name()][s.binding_name().unwrap()].identity,
                    id
                );
            }
            for t in contract.dependent_transfers() {
                assert!(ids.insert(t.identity.variable()));
                assert_eq!(interface.binders[op.name()][&t.name].identity, t.identity);
            }
            if matches!(op, Lock | Unlock) {
                assert_eq!(
                    contract.resource_requires()[0],
                    contract.resource_ensures()[0]
                );
                let [transfer] = contract.dependent_transfers() else {
                    panic!("one dependent state")
                };
                assert_eq!(
                    transfer.source,
                    TransferSource::Payload(
                        contract.resource_requires()[0].binding_identity().unwrap()
                    )
                );
                assert_eq!(transfer.role, if op == Lock { Produce } else { Consume });
            }
        }
        let mut ordinary = crate::kernel::ResourceBinderIds::default();
        for _ in 0..ids.len() {
            assert!(!ids.contains(&ordinary.instance().variable()));
        }
    }

    #[test]
    fn runtime_maps_follow_the_declaration_even_when_all_resource_binders_are_renamed() {
        use CalleeResourceBinderKind::{Produced, Supplied};
        let renamed = runtime::INTERFACE
            .replace("storage:", "bytes:")
            .replace("lifetime", "owner")
            .replace("access", "permission")
            .replace("state:", "contents:")
            .replace("guard:", "held_lock:")
            .replace("child:", "invocation:")
            .replace("if result == 0", "if (0 == result)")
            .replace("ensures result == 0", "ensures 0 == result")
            .replace("requires attr == 0", "requires 0 == attr")
            .replace("requires retval == 0", "requires 0 == retval");
        let runtime = load_interface(&renamed).unwrap();
        let init = &runtime.binders[Init.name()];
        let destroy = &runtime.binders[Destroy.name()];
        assert_eq!(init["bytes"].kind, Supplied);
        assert_eq!(init["owner"].kind, Produced);
        assert_eq!(destroy["bytes"].kind, Produced);
        assert_eq!(
            destroy["contents"].transfer.as_ref().unwrap().source,
            TransferSource::Payload(destroy["owner"].identity)
        );
        for (op, kind) in [(Lock, Produced), (Unlock, Supplied)] {
            let binders = &runtime.binders[op.name()];
            assert_eq!(binders.len(), 3);
            assert_eq!(
                binders["contents"].transfer.as_ref().unwrap().source,
                TransferSource::Payload(binders["permission"].identity)
            );
            assert_eq!(binders["held_lock"].kind, kind);
        }
        check_completion_transfers(&runtime);
    }

    // Load just the affected declaration. Its own error must precede the
    // completeness check for a runtime with missing operations.
    fn rejects_transfer(op: impl PthreadName, old: &str, new: &str, expected: &str) {
        let signature = format!("int {}(", op.name());
        let declaration = runtime::INTERFACE
            .split("\n\n")
            .find(|item| item.contains(&signature))
            .expect("runtime declaration");
        let changed = declaration.replacen(old, new, 1);
        assert_ne!(changed, declaration);
        let error = load_interface(&changed)
            .err()
            .expect("invalid transfer accepted");
        assert!(error.message().contains(expected), "{new}: {error}");
    }

    #[test]
    fn a_projection_requires_an_earlier_input_with_that_association() {
        for (invalid, reason) in [
            ("missing.payload", "type_of requires an earlier input"),
            ("guard.payload", "type_of requires an earlier input"),
            ("access.unknown", "input does not declare this association"),
        ] {
            rejects_transfer(Lock, "access.payload", invalid, reason);
        }
    }

    #[test]
    fn the_selected_transition_requires_the_declared_signature_and_effect() {
        for (original, replacement) in [
            ("requires attr == 0;", ""),
            ("ensures result == 0;", "ensures result == 1;"),
            ("pthread_mutex_t *mutex", "int *mutex"),
            ("consumes storage:", "owns storage:"),
            ("produces guard:", "consumes guard:"),
            (
                "state: type_of(access.payload)",
                "access: type_of(access.payload)",
            ),
            ("produces state: type_of(access.payload);", ""),
        ] {
            let changed = runtime::INTERFACE.replacen(original, replacement, 1);
            assert_ne!(changed, runtime::INTERFACE);
            assert!(load_interface(&changed).is_err(), "{changed}");
        }
        let omitted = &runtime::INTERFACE[..runtime::INTERFACE
            .find("int pthread_mutex_destroy")
            .unwrap()];
        assert!(load_interface(omitted).is_err());
    }

    fn check_completion_transfers(linked: &RuntimeInterface) {
        use crate::kernel::DeferredWorker;
        use runtime::PthreadOperation::{Create, Join};
        assert_eq!(linked.binding.null_parameter(Join.name()), Some(1));
        assert_eq!(linked.binding.null_parameter(Create.name()), Some(1));
        let [transfer] = linked
            .binding
            .interface(Create.name())
            .unwrap()
            .dependent_transfers()
        else {
            panic!("one deferred application");
        };
        assert_eq!(
            transfer.source,
            TransferSource::Suspend {
                slot: 0,
                worker: DeferredWorker::Parameter(2),
                argument: 3,
            }
        );
        assert_eq!(transfer.role, Produce);
        assert_eq!(
            transfer.identity,
            linked.binders[Create.name()]["invocation"].identity
        );
        let join = linked.binding.interface(Join.name()).unwrap();
        assert!(join.dependent_transfers().is_empty());
        let [input] = join.resource_requires() else {
            panic!("one ordinary input")
        };
        assert_eq!(input.role(), Consume);
        assert_eq!(input.family(), ResourceFamily::Completion);
        assert_eq!(
            input.binding_identity(),
            Some(linked.binders[Join.name()]["invocation"].identity)
        );
    }

    #[test]
    fn a_completion_must_match_the_invocation_and_success_condition() {
        use runtime::PthreadOperation::{Create, Join};
        let wrong_call = "the declared completion must refer to this invocation and handle";
        for (op, old, new, reason) in [
            (
                Create,
                "if result == 0",
                "if result != 0",
                "a completion is produced only under",
            ),
            (
                Create,
                "start_routine(arg)",
                "start_routine(attr)",
                wrong_call,
            ),
            (Create, "start_routine(arg)", "missing(arg)", wrong_call),
            (Join, "completion(thread)", "completion(retval)", wrong_call),
            (
                Join,
                "completion(thread)",
                "completion(missing)",
                "unbound variable `missing`",
            ),
        ] {
            rejects_transfer(op, old, new, reason);
        }
    }
}
