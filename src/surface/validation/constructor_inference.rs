//! Constructor type-argument inference.
//!
//! `List::Nil` and `List::Cons(x, xs)` leave out the type arguments of a
//! generic datatype. This pass fills them in during declaration expansion,
//! before validation, so every later pass and the kernel see the fully
//! applied `List<T>::Nil` a proof could have written. The arguments come
//! from one of two places: the constructor's own arguments (`Cons(node,
//! rb_inorder(t))` takes `T` from `rb_inorder`'s result), or the type its
//! position expects (a function's result, a call's parameter, the field of
//! an enclosing constructor, the other side of a comparison, or a typed
//! `let`). A constructor neither fixes is left as written, and validation
//! refuses it with the type arguments to write.
//!
//! The work is local: a constructor reads its direct arguments, and an
//! expected type is pushed only into the positions that are still
//! unapplied. Nothing here decides what a program means; an inferred type
//! is checked by validation and lowering exactly as a written one is.

mod arithmetic;
pub(super) use arithmetic::Site;

use super::*;
use crate::surface::generics::{TypeSubstitution, unify_click_type};
use std::borrow::Cow;
use std::sync::Arc;

#[derive(Default, Clone)]
pub(super) struct Scope {
    /// The current declaration's bounds follow its saved proof scopes.
    type_bounds: Arc<TypeBounds>,
    names: PersistentBinderMap<Option<ClickType>>,
    // Only an intro creates an outer alias. Keep one history per shadowed
    // spelling, so another intro never has to rename older aliases.
    outer: crate::persistent::PersistentMap<
        String,
        crate::kernel::proof::PersistentSequence<Option<ClickType>>,
    >,
}

impl Scope {
    fn named(&self, name: &str) -> Option<Option<ClickType>> {
        let Some(mut base) = name.strip_prefix("outer.") else {
            return self.names.get(name).cloned();
        };
        let mut depth = 1;
        while let Some(rest) = base.strip_prefix("outer.") {
            base = rest;
            depth += 1;
        }
        let aliases = self.outer.get(base)?;
        if depth > aliases.len() {
            return None;
        }
        aliases.recent(depth).pop().cloned()
    }
}

/// A Rust tuple in a program signature carries the same component types
/// as a specification tuple. Use them both when building a tuple and when
/// binding the fields of the match that implements a projection.
fn constructor_application(ty: &ClickType) -> Option<Cow<'_, AlgebraicTypeApplication>> {
    match ty {
        ClickType::Algebraic(application) => Some(Cow::Borrowed(application)),
        _ => crate::surface::tuples::application(ty).map(Cow::Owned),
    }
}

/// The signature of a pure function, predicate or theorem, as inference
/// reads it.
struct Signature {
    /// A helper can forward an operation through its own binder. Retain the
    /// same argument for dependency checking as for later instantiation.
    forwards_members: bool,
    type_parameters: Vec<String>,
    parameters: Vec<ClickType>,
    result: Option<ClickType>,
}

impl Signature {
    fn new(type_parameters: &[String], parameters: &[FunctionParameter]) -> Self {
        Self {
            forwards_members: false,
            type_parameters: type_parameters.to_vec(),
            parameters: parameters
                .iter()
                .map(|parameter| parameter.click_type().clone())
                .collect(),
            result: None,
        }
    }
}

/// Which signature table a call's name is read from.
#[derive(Clone, Copy)]
pub(super) enum CallKind {
    Definition,
    Function,
    Predicate,
    Condition,
    Theorem,
}

/// Keep source names independent of specification binders. In particular
/// `program::result` names a parameter or local even in a postcondition.
#[derive(Default, Clone)]
struct ProgramBindings {
    parameters: Arc<BTreeMap<String, (ClickType, bool)>>,
    locals: Option<Arc<BTreeMap<String, InterfaceType>>>,
    local_references: Option<Arc<BTreeSet<String>>>,
}

impl ProgramBindings {
    fn get(&self, name: &str) -> Option<ClickType> {
        self.parameters
            .get(name)
            .map(|(ty, _)| ty.clone())
            .or_else(|| {
                self.locals
                    .as_ref()?
                    .get(name)
                    .copied()
                    .map(ClickType::Program)
            })
    }

    fn is_reference(&self, name: &str) -> bool {
        if let Some((_, reference)) = self.parameters.get(name) {
            return *reference;
        }
        self.local_references
            .as_ref()
            .is_some_and(|refs| refs.contains(name))
    }
}

/// What inference reads: each datatype's definition, each signature, and
/// the types of the names in scope. `None` for a name marks a binder that
/// shadows an outer name with a type inference does not know.
pub(super) struct ConstructorTypes {
    declarations: Arc<Declarations>,
    variables: std::cell::RefCell<Scope>,
    program: std::cell::RefCell<ProgramBindings>,
}

pub(super) struct SavedTypes {
    declarations: Arc<Declarations>,
    variables: Scope,
    program: ProgramBindings,
}

impl SavedTypes {
    pub(super) fn open(&self) -> ConstructorTypes {
        ConstructorTypes {
            declarations: self.declarations.clone(),
            variables: self.variables.clone().into(),
            program: self.program.clone().into(),
        }
    }
}

struct Declarations {
    bounds: Arc<bounds::Catalog>,
    imports: Option<Arc<bounds::Catalog>>,
    datatypes: BTreeMap<String, AlgebraicTypeDefinition>,
    packability: std::sync::OnceLock<Result<crate::kernel::DatatypeDeclarations, String>>,
    variants: BTreeMap<(String, String), usize>,
    functions: BTreeMap<String, Signature>,
    predicates: BTreeMap<String, Signature>,
    // A projected receiver may be discarded before declaration validation.
    // Retain only the signatures needed by the ordinary operand checker.
    operand_functions: BTreeMap<String, ClickFunctionType>,
    operand_predicates: BTreeMap<String, PredicateDefinition>,
    theorems: BTreeMap<String, Signature>,
    /// Each library type's methods: the Click library functions over it,
    /// by the type's name, the method's name and its argument count. A name
    /// two library functions share is ambiguous and maps to `None`.
    methods: BTreeMap<(String, String, usize), Option<String>>,
    /// Skip constructor inference when no datatype takes arguments.
    /// Machine calculations still need signatures and lexical bindings.
    generic_datatypes: bool,
}

impl Declarations {
    fn datatypes(&self) -> Result<&crate::kernel::DatatypeDeclarations, String> {
        self.packability
            .get_or_init(|| {
                datatype_declarations::compile(
                    &self.datatypes.values().cloned().collect::<Vec<_>>(),
                )
            })
            .as_ref()
            .map_err(Clone::clone)
    }

    /// A forwarded predicate has a Boolean value in a term position,
    /// such as a match arm or a comparison raised from a proof state.
    fn value_signature(&self, name: &str) -> Option<&Signature> {
        self.functions
            .get(name)
            .or_else(|| self.predicates.get(name).filter(|p| p.result.is_some()))
    }
}

impl ConstructorTypes {
    pub(super) fn snapshot(&self) -> SavedTypes {
        SavedTypes {
            declarations: self.declarations.clone(),
            variables: self.variables.borrow().clone(),
            program: self.program.borrow().clone(),
        }
    }

    pub(super) fn new<'a>(
        datatypes: impl IntoIterator<Item = &'a AlgebraicTypeDefinition>,
        functions: impl IntoIterator<Item = &'a ClickFunctionDefinition>,
        predicates: impl IntoIterator<Item = &'a PredicateDefinition>,
        theorems: impl IntoIterator<Item = &'a TheoremDefinition>,
    ) -> Self {
        let datatypes = datatypes
            .into_iter()
            .map(|definition| (definition.name().to_string(), definition.clone()))
            .collect::<BTreeMap<_, _>>();
        let variants = datatypes
            .iter()
            .flat_map(|(name, definition)| {
                definition
                    .variants()
                    .iter()
                    .enumerate()
                    .map(move |(index, variant)| {
                        ((name.clone(), variant.name().to_string()), index)
                    })
            })
            .collect();
        let generic_datatypes = datatypes
            .values()
            .any(|definition| !definition.type_parameters().is_empty());
        let functions = functions
            .into_iter()
            .map(|definition| {
                let mut signature =
                    Signature::new(definition.type_parameters(), definition.parameters());
                signature.forwards_members = definition
                    .type_bounds
                    .values()
                    .flatten()
                    .any(|name| !bounds::builtin(name));
                signature.result = Some(definition.return_type().clone());
                (definition.name().to_string(), signature)
            })
            .collect::<BTreeMap<_, _>>();
        let mut methods = BTreeMap::new();
        for (name, signature) in &functions {
            if let Some(module_function) = name.strip_prefix("click::")
                && let Some((_, method)) = module_function.rsplit_once("::")
                && let Some(ClickType::Algebraic(first)) = signature.parameters.first()
            {
                methods
                    .entry((
                        first.name.clone(),
                        method.to_string(),
                        signature.parameters.len() - 1,
                    ))
                    .and_modify(|function: &mut Option<String>| *function = None)
                    .or_insert_with(|| Some(name.clone()));
            }
        }
        Self {
            declarations: Arc::new(Declarations {
                bounds: Default::default(),
                imports: None,
                datatypes,
                packability: Default::default(),
                operand_functions: BTreeMap::new(),
                operand_predicates: BTreeMap::new(),
                variants,
                functions,
                methods,
                predicates: predicates
                    .into_iter()
                    .map(|definition| {
                        let mut signature =
                            Signature::new(definition.type_parameters(), definition.parameters());
                        signature.forwards_members = definition
                            .type_bounds
                            .values()
                            .flatten()
                            .any(|name| !bounds::builtin(name));
                        if definition.body().is_none() {
                            signature.result = Some(ClickType::Program(InterfaceType::Bool));
                        }
                        (definition.name().to_string(), signature)
                    })
                    .collect(),
                theorems: theorems
                    .into_iter()
                    .map(|definition| {
                        (
                            definition.name().to_string(),
                            Signature::new(definition.type_parameters(), definition.parameters()),
                        )
                    })
                    .collect(),
                generic_datatypes,
            }),
            variables: Default::default(),
            program: Default::default(),
        }
    }

    pub(super) fn with_bounds<'a>(
        mut self,
        file: &ClickFile,
        imports: Option<&ClickFile>,
        visible: impl Iterator<Item = &'a ClickFile>,
    ) -> Self {
        let declarations = Arc::get_mut(&mut self.declarations).expect("new declaration scope");
        declarations.bounds = file.bounds.clone();
        declarations.imports = imports.map(|file| file.bounds.clone());
        if !file.bounds.projections.is_empty() {
            for module in visible {
                for function in module.click_function_definitions() {
                    crate::instrumentation::record_deterministic_work(1);
                    declarations.operand_functions.insert(
                        function.name().into(),
                        definition_validation::function_type(function),
                    );
                }
                for predicate in module.predicate_definitions() {
                    crate::instrumentation::record_deterministic_work(1);
                    declarations.operand_predicates.insert(
                        predicate.name().into(),
                        PredicateDefinition {
                            name: predicate.name().into(),
                            type_bounds: predicate.type_bounds.clone(),
                            type_parameters: predicate.type_parameters().to_vec(),
                            parameters: predicate.parameters().to_vec(),
                            body: None,
                        },
                    );
                }
            }
        }
        self
    }

    /// Check the member at the selected program type before substitution.
    /// An empty guard still has a typed receiver, just like a predicate
    /// whose definition never mentions its argument.
    pub(super) fn projection(
        &self,
        name: &str,
        arguments: &mut CallArguments,
    ) -> Result<Option<SyntaxProposition>, ClickError> {
        let Some(projection) = self.declarations.bounds.projections.get(name) else {
            return Ok(None);
        };
        let member = projection.member.as_str();
        self.resolve_call(CallKind::Predicate, member, arguments)?;
        let signature = self
            .declarations
            .predicates
            .get(member)
            .ok_or_else(|| ClickError::new(format!("unknown program predicate `{member}`")))?;
        let ([ty], [receiver]) = (arguments.types.as_ref(), arguments.values.as_mut_slice()) else {
            return Err(ClickError::new(format!(
                "`{member}` expects one type and one receiver"
            )));
        };
        if integer_inference::explicit_argument_context(ty, receiver) {
            self.check_calculation(receiver, ty)?;
        }
        let declarations = &self.declarations;
        let variables = self.variables.borrow();
        let program = self.program.borrow();
        let actual = algebraic_types::validate_operand(
            receiver,
            algebraic_types::OperandScope {
                catalog: &declarations.bounds,
                datatypes: declarations.datatypes().map_err(ClickError::new)?,
                type_bounds: &variables.type_bounds,
                predicates: &declarations.operand_predicates,
                definitions: &declarations.datatypes,
                rigid_parameters: false,
            },
            &format!("`{member}`"),
            |name| match name {
                SurfaceBinder::Generated(id) => variables.names.get(id).cloned().flatten(),
                SurfaceBinder::Written(name) => {
                    variables.named(name).unwrap_or_else(|| program.get(name))
                }
            },
            |name| program.get(name),
            |name| declarations.operand_functions.get(name).cloned(),
        )
        .map_err(ClickError::new)?;
        if actual.is_none() && !integer_inference::is_bare_numeral(receiver) {
            return Err(ClickError::new(format!(
                "cannot determine the type of `{}` in `{member}<{}>`",
                diagnostics::describe_contract_expression(receiver),
                describe_click_type(ty)
            )));
        }
        generics::infer_type_substitution(
            "predicate",
            member,
            &signature.type_parameters,
            signature.parameters.iter(),
            arguments,
            [actual],
        )
        .map_err(ClickError::new)?;
        projection
            .apply(arguments)
            .map(Some)
            .map_err(ClickError::new)
    }

    /// Resolve a concrete predicate to its checked definition before
    /// resource footprint analysis and reveal. A forwarded call retains
    /// its signature for selection when a generic theorem is instantiated.
    pub(super) fn resolve_predicate(
        &self,
        kind: CallKind,
        mut name: String,
        mut arguments: CallArguments,
    ) -> Result<SyntaxProposition, ClickError> {
        if let Some(substitution) = self.resolve_call(kind, &name, &mut arguments)? {
            // A guard, like a match arm, needs the member's Boolean
            // value. Retain the slot for both concrete and late selection.
            if matches!(kind, CallKind::Condition) {
                return Ok(bool_truth(SyntaxTerm::Call { name, arguments }));
            }
            if !substitution.is_empty()
                && let Some(target) = self
                    .declarations
                    .bounds
                    .predicate_binding(self.declarations.imports.as_deref(), &name, &substitution)
                    .map_err(ClickError::new)?
            {
                // The implementation can be *less* constrained than its
                // instance. Discharge the latter's premises before erasing
                // the slot, including in a reveal or a resource footprint.
                let declarations = &self.declarations;
                for (p, ty) in target.instance.type_parameters.iter().zip(target.arguments) {
                    if let Some(required) = target.instance.type_bounds.get(p) {
                        generics::Evidence {
                            catalog: &declarations.bounds,
                            imports: declarations.imports.as_deref(),
                            allowed: &self.variables.borrow().type_bounds,
                            source: None,
                        }
                        .check(required, ty, || declarations.datatypes())
                        .map_err(ClickError::new)?;
                    }
                }
                name = target.name.to_owned();
                arguments.types = target.arguments.into();
            }
        }
        Ok(SyntaxProposition::PredicateCall { name, arguments })
    }

    /// Begin a declaration whose parameters are `parameters`.
    pub(super) fn enter_declaration(
        &self,
        parameters: impl IntoIterator<Item = (String, ClickType)>,
        bounds: &TypeBounds,
    ) {
        self.program.take();
        self.variables.replace(Scope {
            type_bounds: Arc::new(bounds.clone()),
            names: parameters
                .into_iter()
                .map(|(name, click_type)| (name, Some(click_type)))
                .collect(),
            outer: Default::default(),
        });
    }

    pub(super) fn enter_program(
        &self,
        signature: &FunctionSignature,
        locals: Option<&parser::FunctionLocals>,
    ) {
        self.enter_declaration(
            (signature.return_type() != InterfaceType::Void)
                .then(|| ("result".to_string(), signature.return_click_type())),
            &NO_TYPE_BOUNDS,
        );
        self.enter_program_parameters(signature.parameters(), locals);
    }

    pub(super) fn enter_program_parameters(
        &self,
        parameters: &[FunctionParameter],
        locals: Option<&parser::FunctionLocals>,
    ) {
        self.program.replace(ProgramBindings {
            parameters: parameters
                .iter()
                .map(|p| {
                    (
                        p.name().to_owned(),
                        (p.click_type().clone(), p.is_reference()),
                    )
                })
                .collect::<BTreeMap<_, _>>()
                .into(),
            locals: locals.map(|l| l.types.clone()),
            local_references: locals.map(|l| l.references.clone()),
        });
    }

    /// Bind `name` to `click_type` for a nested scope, `None` when its type
    /// is not known, returning the scope it ends with [`Self::restore`].
    pub(super) fn bind(
        &self,
        name: impl Into<SurfaceBinder>,
        click_type: Option<ClickType>,
    ) -> Scope {
        let mut variables = self.variables.borrow_mut();
        let scope = variables.clone();
        variables.names.insert(name, click_type);
        scope
    }

    /// Preserve the previous value under the same alias used by the
    /// proof driver. A qualified program name still reads the source index.
    pub(super) fn introduce(
        &self,
        rename: Option<SurfaceBinder>,
        binder: &SurfaceBinder,
        written: Option<&str>,
        ty: ClickType,
    ) -> Scope {
        // Capture-avoiding substitution can give the quantifier a fresh
        // identity. The intro still uses its written name.
        let name = rename
            .or_else(|| written.map(SurfaceBinder::from))
            .unwrap_or_else(|| binder.clone());
        let previous = self.bind(&name, Some(ty));
        if let SurfaceBinder::Written(name) = name
            && let Some(shadowed) = previous
                .names
                .get(&name)
                .cloned()
                .or_else(|| self.program.borrow().get(&name).map(Some))
        {
            let mut aliases = previous.outer.get(&name).cloned().unwrap_or_default();
            aliases.push(shadowed);
            self.variables.borrow_mut().outer.insert(name, aliases);
        }
        previous
    }

    pub(super) fn intro_shadows(&self, name: &str) -> bool {
        self.variables.borrow().outer.contains_key(name)
    }

    /// The parser leaves bare scalar references as bindings in an
    /// implicit intro. Any nearer specification name wins, including
    /// let bindings nested inside the introduction.
    pub(super) fn reads_reference(&self, name: &str) -> bool {
        self.program.borrow().is_reference(name)
            && !self.variables.borrow().names.contains_key(name)
    }

    /// Read both endpoints before introducing the item, which can shadow
    /// either endpoint.
    pub(super) fn range_item(&self, start: &SyntaxTerm, end: &SyntaxTerm) -> ClickType {
        let bound = |term| self.operand_type(term).and_then(|ty| ty.interface_type());
        ClickType::Program(integer_inference::range_item_type(bound(start), bound(end)))
    }

    /// Use the same accumulator type both in the body and when a
    /// surrounding expression reads the completed fold as an argument.
    pub(super) fn fold_binders(
        &self,
        start: &SyntaxTerm,
        end: &SyntaxTerm,
        initial: &SyntaxTerm,
        integer_context: bool,
    ) -> (ClickType, ClickType) {
        integer_inference::fold_binders(
            self.operand_type(start),
            self.operand_type(end),
            integer_context || self.operand_type(initial) == Some(ClickType::Integer),
        )
    }

    /// The body can establish an Integer accumulator independently of
    /// the initial literal, e.g. through a call returning Integer. Mask
    /// both fold names so a like-named outer binding cannot decide.
    pub(super) fn integer_fold_body(
        &self,
        body: &SyntaxTerm,
        accumulator: &SurfaceBinder,
        item: &SurfaceBinder,
    ) -> bool {
        self.with_scope(|| {
            self.bind(accumulator, None);
            self.bind(item, None);
            super::type_validation::integer_signal(body, &BinderSet::new(), &|term| match term {
                SyntaxTerm::Call { name, .. } => self
                    .declarations
                    .functions
                    .get(name)
                    .is_some_and(|function| function.result == Some(ClickType::Integer)),
                _ => self.known_type(term) == Some(ClickType::Integer),
            })
        })
    }

    /// End the bindings made since `scope`.
    pub(super) fn restore(&self, scope: Scope) {
        self.variables.replace(scope);
    }

    fn variant_fields<'a>(
        &self,
        definition: &'a AlgebraicTypeDefinition,
        variant: &str,
        arity: usize,
    ) -> Option<&'a [AlgebraicFieldType]> {
        let index = self
            .declarations
            .variants
            .get(&(definition.name().to_owned(), variant.to_owned()))?;
        let fields = definition.variants().get(*index)?.fields();
        (fields.len() == arity).then_some(fields)
    }

    /// Whether `application` names a generic datatype and leaves out its
    /// type arguments.
    fn unapplied(&self, application: &AlgebraicTypeApplication) -> bool {
        !application.rigid
            && application.arguments.is_empty()
            && self
                .declarations
                .datatypes
                .get(&application.name)
                .is_some_and(|definition| !definition.type_parameters().is_empty())
    }

    /// Whether `expression` still has an unapplied constructor in a
    /// position whose type is the expression's own.
    fn pending(&self, expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::AlgebraicConstructor { algebraic_type, .. } => {
                self.unapplied(algebraic_type)
            }
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => self.pending(then_branch) || self.pending(else_branch),
            SyntaxTerm::AlgebraicMatch { arms, .. } => {
                arms.iter().any(|arm| self.pending(&arm.body))
            }
            SyntaxTerm::Let { body, .. } => self.pending(body),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.pending(inner),
            _ => false,
        }
    }

    /// The type `expression` has without looking at its surroundings, when
    /// inference can read it off directly.
    fn known_type(&self, expression: &SyntaxTerm) -> Option<ClickType> {
        if let Some(id) = expression.generated_binder() {
            return self.variables.borrow().names.get(&id).cloned().flatten();
        }
        match expression {
            SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
            | SyntaxTerm::Multiply(..)
            | SyntaxTerm::Negate(_) => self.independent_type(expression),
            SyntaxTerm::Call { name, .. }
                if name == "to_integer" || integer_truncation::is_integer_truncation(name) =>
            {
                Some(ClickType::Integer)
            }
            SyntaxTerm::Package { form, .. } => Some(ClickType::Algebraic(form.result())),
            SyntaxTerm::TypeValue(_) | SyntaxTerm::TypeOf(_) => Some(ClickType::type_value()),
            SyntaxTerm::MachineContext(ty, _) => Some(machine_context::lexical_type(*ty)),
            SyntaxTerm::IntegerContext(_) => Some(ClickType::Integer),
            SyntaxTerm::AlgebraicConstructor { algebraic_type, .. }
            | SyntaxTerm::AlgebraicVariable { algebraic_type, .. } => (!self
                .unapplied(algebraic_type))
            .then(|| ClickType::Algebraic(algebraic_type.clone())),
            SyntaxTerm::ResourceField(access) => access.click_type.clone(),
            // A match on a record field binds the same payload types as
            // a match on a local of that field's declared type.
            SyntaxTerm::Field {
                field_type: Some(ty),
                ..
            } => Some(ClickType::Program(*ty)),
            SyntaxTerm::ProgramBinding(name) => self.program.borrow().get(name),
            // An address is the program's pointer even under a binder
            // with the same spelling. Indexing it reads the referent.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::ReferenceCarrier(referent),
            )) => self.program.borrow().get(referent.named()?),
            // A declaration named by its selector has its declared type.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name @ crate::kernel::BindingName::Local(_),
            )) => name
                .program_type()
                .map(|ty| ClickType::Program(InterfaceType::from(ty))),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self
                .variables
                .borrow()
                .named(name)
                .unwrap_or_else(|| self.program.borrow().get(name)),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.known_type(inner),
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => self
                .known_type(then_branch)
                .or_else(|| self.known_type(else_branch)),
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                let exact = self.integer_fold_body(body, accumulator, item);
                Some(self.fold_binders(start, end, initial, exact).0)
            }
            // A tuple projection, `t.1`, has its component's type.
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
                let index = crate::surface::tuples::projected_index(arms)?;
                crate::surface::tuples::application(&self.known_type(scrutinee)?)?
                    .arguments
                    .get(index)
                    .cloned()
            }
            SyntaxTerm::Call { name, arguments } => {
                let signature = self.declarations.value_signature(name)?;
                let result = signature.result.as_ref()?;
                if signature.type_parameters.is_empty() {
                    return Some(result.clone());
                }
                // The nested call has already selected its own domains and
                // defaults. An outer call cannot supply types across it.
                if !arguments.types.is_empty() {
                    let substitution = generics::explicit_substitution(
                        "function",
                        name,
                        &signature.type_parameters,
                        &arguments.types,
                    )
                    .ok()?;
                    return generics::instantiate_click_type(result, &substitution).ok();
                }
                // A selected calculation records a direct result parameter.
                // Read that decision without walking back down nested calls.
                if matches!(result, ClickType::Parameter(_)) {
                    for (parameter, arg) in signature.parameters.iter().zip(arguments) {
                        if result == parameter
                            && matches!(
                                arg,
                                SyntaxTerm::MachineContext(..) | SyntaxTerm::IntegerContext(_)
                            )
                        {
                            return self.known_type(arg);
                        }
                    }
                }
                let substitution = generics::infer_type_substitution(
                    "function",
                    name,
                    &signature.type_parameters,
                    signature.parameters.iter(),
                    arguments,
                    signature
                        .parameters
                        .iter()
                        .zip(arguments)
                        .map(|(parameter, arg)| {
                            if type_needs_instantiation(parameter) {
                                self.operand_type(arg)
                            } else {
                                None
                            }
                        }),
                )
                .ok()?;
                generics::instantiate_click_type(result, &substitution).ok()
            }
            _ => None,
        }
    }

    /// Fill in an unapplied constructor's type arguments from its own
    /// arguments, then push field types into arguments that are still
    /// unapplied. Called once per constructor, after its arguments.
    pub(super) fn resolve_constructor(
        &self,
        expression: &mut SyntaxTerm,
    ) -> Result<(), ClickError> {
        if !self.declarations.generic_datatypes {
            return Ok(());
        }
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } = expression
        else {
            return Ok(());
        };
        if self.unapplied(algebraic_type) {
            let Some(definition) = self.declarations.datatypes.get(&algebraic_type.name) else {
                return Ok(());
            };
            let Some(fields) = self.variant_fields(definition, variant, arguments.len()) else {
                return Ok(());
            };
            let parameters = definition.type_parameters();
            let pattern = AlgebraicTypeApplication {
                rigid: false,
                name: algebraic_type.name.clone(),
                arguments: parameters
                    .iter()
                    .map(|parameter| ClickType::Parameter(parameter.clone()))
                    .collect(),
            };
            let allowed = parameters
                .iter()
                .map(String::as_str)
                .collect::<BTreeSet<_>>();
            let mut substitution = TypeSubstitution::new();
            for (field, argument) in fields.iter().zip(arguments.iter_mut()) {
                let actual = if matches!(field, AlgebraicFieldType::Parameter(_)) {
                    self.independent_type(argument)
                } else {
                    self.known_type(argument)
                };
                let (Ok(field), Some(actual)) =
                    (instantiate_field_type(definition, &pattern, field), actual)
                else {
                    continue;
                };
                if unify_click_type(&field, &actual, &allowed, &mut substitution).is_err() {
                    return Ok(());
                }
            }
            let Some(inferred) = parameters
                .iter()
                .map(|parameter| substitution.get(parameter).cloned())
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(());
            };
            algebraic_type.arguments = inferred;
        }
        self.push_into_fields(algebraic_type, variant, arguments)?;
        Ok(())
    }

    fn push_into_fields(
        &self,
        application: &AlgebraicTypeApplication,
        variant: &str,
        arguments: &mut [SyntaxTerm],
    ) -> Result<(), ClickError> {
        if !arguments
            .iter()
            .any(|arg| self.pending(arg) || integer_inference::contextual(arg))
        {
            return Ok(());
        }
        let Some(definition) = self.declarations.datatypes.get(&application.name) else {
            return Ok(());
        };
        let Some(fields) = self.variant_fields(definition, variant, arguments.len()) else {
            return Ok(());
        };
        for (field, argument) in fields.iter().zip(arguments.iter_mut()) {
            let calculation = matches!(field, AlgebraicFieldType::Parameter(_))
                && integer_inference::contextual(argument)
                && !integer_inference::is_bare_numeral(argument);
            if (calculation || self.pending(argument))
                && let Ok(expected) = instantiate_field_type(definition, application, field)
            {
                if calculation {
                    self.check_calculation(argument, &expected)?;
                }
                self.push_expected(argument, &expected)?;
            }
        }
        Ok(())
    }

    pub(super) fn is_unsigned_parameter(&self, name: &str) -> bool {
        self.variables
            .borrow()
            .type_bounds
            .get(name)
            .is_some_and(|set| set.contains("uintn"))
    }

    pub(super) fn is_signed_parameter(&self, name: &str) -> bool {
        self.variables
            .borrow()
            .type_bounds
            .get(name)
            .is_some_and(|set| set.contains("intn"))
    }

    fn is_word_parameter(&self, name: &str) -> bool {
        self.is_unsigned_parameter(name) || self.is_signed_parameter(name)
    }

    /// Give the unapplied constructors in `expression`'s own result
    /// positions the type `expected`.
    pub(super) fn push_expected(
        &self,
        expression: &mut SyntaxTerm,
        expected: &ClickType,
    ) -> Result<(), ClickError> {
        if let ClickType::Parameter(name) = expected
            && self.is_word_parameter(name)
            && integer_inference::contextual(expression)
        {
            return self.check_calculation(expression, expected);
        }
        if !self.declarations.generic_datatypes {
            return Ok(());
        }
        let Some(expected_application) = constructor_application(expected) else {
            return Ok(());
        };
        match expression {
            SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments,
            } => {
                if self.unapplied(algebraic_type) {
                    let arity = self
                        .declarations
                        .datatypes
                        .get(&algebraic_type.name)
                        .map_or(0, |definition| definition.type_parameters().len());
                    if expected_application.rigid
                        || expected_application.name != algebraic_type.name
                        || expected_application.arguments.len() != arity
                    {
                        return Ok(());
                    }
                    algebraic_type
                        .arguments
                        .clone_from(&expected_application.arguments);
                }
                self.push_into_fields(algebraic_type, variant, arguments)?;
            }
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.push_expected(then_branch, expected)?;
                self.push_expected(else_branch, expected)?;
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => {
                for arm in arms {
                    self.push_expected(&mut arm.body, expected)?;
                }
            }
            SyntaxTerm::Let { body, .. } => self.push_expected(body, expected)?,
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.push_expected(inner, expected)?,
            _ => {}
        }
        Ok(())
    }

    /// Resolve a written list against the declaration, even when no
    /// constructor needs a hint. This also checks phantom parameters before
    /// a use can erase them. For predicate members, also return the
    /// substitution so the proposition can select its implementation.
    pub(super) fn resolve_call(
        &self,
        kind: CallKind,
        name: &str,
        arguments: &mut CallArguments,
    ) -> Result<Option<TypeSubstitution>, ClickError> {
        let explicit = !arguments.types.is_empty();
        let member = !matches!(kind, CallKind::Theorem)
            && name.contains("::")
            && self
                .declarations
                .predicates
                .get(name)
                .is_some_and(|p| p.result.is_some());
        let pending =
            self.declarations.generic_datatypes && arguments.iter().any(|arg| self.pending(arg));
        // Give even a single numeral its selected domain before an
        // argument validator can ask for a native type (it may have none).
        let calculation = integer_inference::contextual;
        let forward = !explicit
            && match kind {
                CallKind::Predicate | CallKind::Condition => self.declarations.predicates.get(name),
                CallKind::Function => self.declarations.value_signature(name),
                _ => None,
            }
            .is_some_and(|signature| signature.forwards_members);
        if !member && !forward && !explicit && !pending && !arguments.iter().any(calculation) {
            return Ok(None);
        }
        let (kind, signature) = match kind {
            CallKind::Definition if self.declarations.predicates.contains_key(name) => {
                ("predicate", self.declarations.predicates.get(name))
            }
            CallKind::Definition | CallKind::Function => {
                ("function", self.declarations.value_signature(name))
            }
            CallKind::Predicate | CallKind::Condition => {
                ("predicate", self.declarations.predicates.get(name))
            }
            CallKind::Theorem => ("theorem", self.declarations.theorems.get(name)),
        };
        let Some(signature) = signature else {
            return if explicit {
                Err(ClickError::new(format!("unknown generic {kind} `{name}`")))
            } else {
                Ok(None)
            };
        };

        let substitution = if explicit {
            let substitution = generics::explicit_substitution(
                kind,
                name,
                &signature.type_parameters,
                &arguments.types,
            )
            .map_err(ClickError::new)?;
            if signature.parameters.len() != arguments.len() {
                return Err(ClickError::new(format!(
                    "{kind} `{name}` expects {} argument(s), got {}",
                    signature.parameters.len(),
                    arguments.len()
                )));
            }
            for ty in &arguments.types {
                self.validate_type_argument(ty, name)?;
            }
            substitution
        } else if signature.type_parameters.is_empty() {
            TypeSubstitution::new()
        } else if signature.parameters.len() == arguments.len()
            && (member
                || forward
                || pending
                || signature
                    .parameters
                    .iter()
                    .zip(arguments.iter())
                    .any(|(ty, arg)| matches!(ty, ClickType::Parameter(_)) && calculation(arg)))
        {
            self.infer_arguments(kind, name, signature, arguments)?
        } else {
            return Ok(None);
        };
        for (parameter, argument) in signature.parameters.iter().zip(arguments.iter_mut()) {
            if (self.pending(argument) || (explicit && calculation(argument)))
                && let Some(expected) =
                    instantiate(parameter, &signature.type_parameters, &substitution)
            {
                self.push_expected(argument, &expected)?;
            }
        }
        // A guard or match arm can be instantiated later, after lowering
        // has substituted a program pointer for a typed binder. Preserve
        // the inferred receiver here, just like a written type argument.
        if (member || forward) && !explicit && substitution.len() == signature.type_parameters.len()
        {
            arguments.types = signature
                .type_parameters
                .iter()
                .map(|p| substitution[p].clone())
                .collect();
        }
        Ok(member.then_some(substitution))
    }

    fn validate_type_argument(&self, ty: &ClickType, name: &str) -> Result<(), ClickError> {
        match ty {
            ClickType::Algebraic(app) => {
                validate_type_application(app, &self.declarations.datatypes, name)
            }
            ClickType::Resource
            | ClickType::Proposition
            | ClickType::Function { .. }
            | ClickType::Program(InterfaceType::Void) => Err(ClickError::new(format!(
                "`{}` is not a value type for a type argument of `{name}`",
                describe_click_type(ty)
            ))),
            _ => Ok(()),
        }
    }

    /// The library function a method of `type_name` names: the function of
    /// the Click library called `method` whose first parameter is a
    /// `type_name` and which takes `arguments` more. A library type's
    /// methods are its library module's functions over it, so a new type
    /// brings its methods with its functions, and a program's own pure
    /// functions are not methods. One lookup in the index built with the
    /// signatures.
    fn library_method(&self, type_name: &str, method: &str, arguments: usize) -> Option<&str> {
        self.declarations
            .methods
            .get(&(type_name.to_string(), method.to_string(), arguments))?
            .as_deref()
    }

    /// The method call `receiver.method(arguments)` as what it means for
    /// the receiver's type (`design/typed-method-resolution.md`): a slice's
    /// `len()` is `slice::len(receiver)`, its `[i]` a read through
    /// `slice::as_ptr(receiver)`, and its `[a..b]` `slice::subslice(receiver,
    /// a, b)`. A receiver
    /// whose type has no such method is refused with the type and method.
    pub(super) fn resolve_method(
        &self,
        receiver: SyntaxTerm,
        method: &str,
        arguments: Vec<SyntaxTerm>,
    ) -> Result<SyntaxTerm, ClickError> {
        let receiver_type = self.known_type(&receiver);
        // A tuple projection, `t.1` (`design/tuples.md`).
        if let Some(index) = crate::surface::tuples::projection_method_index(method) {
            let written = crate::surface::diagnostics::describe_contract_expression(&receiver);
            let arity = receiver_type
                .as_ref()
                .and_then(crate::surface::tuples::application)
                .and_then(|application| crate::surface::tuples::arity(&application.name));
            return match &receiver_type {
                Some(click_type) if arity.is_some() => {
                    let arity = arity.expect("checked above");
                    if index < arity {
                        Ok(crate::surface::tuples::projection(receiver, arity, index))
                    } else {
                        Err(ClickError::new(format!(
                            "`{written}{method}`: the tuple type `{}` has no component {index}",
                            super::describe_click_type(click_type)
                        )))
                    }
                }
                Some(click_type) => Err(ClickError::new(format!(
                    "`{written}{method}`: `{}` is not a tuple, so it has no component {index}",
                    super::describe_click_type(click_type)
                ))),
                None => Err(ClickError::new(format!(
                    "`{written}{method}`: the type of `{written}` is not known here, so its \
                     component {index} cannot be selected; a projection applies to a tuple"
                ))),
            };
        }
        // A string slice's methods are `str`'s: its length, data pointer and
        // bytes, and nothing else a byte slice has.
        if receiver_type == Some(ClickType::Program(InterfaceType::Str.ptr()))
            && let Some(resolved) = str_method(receiver.clone(), method, &arguments)
        {
            return Ok(resolved);
        }
        // A slice, or a slice built from its parts whether or not its element
        // type is known here.
        let slice_type = matches!(
            &receiver_type,
            Some(ClickType::Program(InterfaceType::Pointer(interned!(
                InterfaceType::Slice(_)
            ))))
        ) || slice_parts(&receiver).is_some();
        if slice_type
            && let Some(resolved) = slice_method(receiver.clone(), method, arguments.clone())
        {
            return Ok(resolved);
        }
        if let Some(ClickType::Algebraic(application)) = &receiver_type {
            if let Some(owner) =
                crate::languages::rust::standard_library::indexed_owner(&application.name)
            {
                let projection = match (method, arguments.len()) {
                    ("[]", 1) => Some(owner.element),
                    ("len", 0) => Some(owner.length),
                    _ => None,
                };
                if let Some(name) = projection {
                    return Ok(SyntaxTerm::Call {
                        name: name.to_owned(),
                        arguments: std::iter::once(receiver)
                            .chain(arguments)
                            .collect::<Vec<_>>()
                            .into(),
                    });
                }
            }
            // Any other method is the library function of that name over
            // the receiver's type: `v.len()` is `vec::len(v)`.
            if let Some(function) = self.library_method(&application.name, method, arguments.len())
            {
                return Ok(SyntaxTerm::Call {
                    name: function.to_string(),
                    arguments: std::iter::once(receiver)
                        .chain(arguments)
                        .collect::<Vec<_>>()
                        .into(),
                });
            }
        }
        // An index on a value of another type, such as a sequence, keeps
        // the index it always was.
        if method == "[]"
            && let [index] = arguments.as_slice()
            && !matches!(
                &receiver_type,
                Some(
                    ClickType::Algebraic(_)
                        | ClickType::Program(InterfaceType::Pointer(interned!(
                            InterfaceType::Slice(_) | InterfaceType::Str
                        )))
                )
            )
        {
            return Ok(SyntaxTerm::Index(
                Box::new(receiver),
                Box::new(index.clone()),
            ));
        }
        let written =
            crate::surface::diagnostics::describe_contract_expression(&SyntaxTerm::MethodCall {
                receiver: Box::new(receiver),
                method: method.to_string(),
                arguments,
            });
        Err(ClickError::new(match receiver_type {
            Some(click_type) => format!(
                "`{written}`: `{}` has no method `{method}`",
                super::describe_click_type(&click_type)
            ),
            None => format!(
                "`{written}`: the receiver's type is not known here, so its method `{method}` \
                 cannot be resolved; a method applies to a value of a Click type, such as a slice"
            ),
        }))
    }

    /// Parsing cannot tell whether the return parameter of a generic call
    /// is Integer. Complete the ordinary comparison rewrite once we have
    /// the signature and the types of the lexical arguments.
    pub(super) fn observe_generic_comparison(&self, left: &mut SyntaxTerm, right: &mut SyntaxTerm) {
        let exact_call = |term: &SyntaxTerm| {
            matches!(term, SyntaxTerm::Call { name, .. }
                if self.declarations.functions.get(name).is_some_and(|signature|
                    matches!(signature.result, Some(ClickType::Parameter(_)))))
                && self.known_type(term) == Some(ClickType::Integer)
        };
        let machine = if exact_call(left) {
            right
        } else if exact_call(right) {
            left
        } else {
            return;
        };
        // The result also types a flexible operand on the other side.
        // In particular a numeral may exceed every native width.
        if integer_inference::literal_across_states(machine) {
            let literal = std::mem::replace(machine, SyntaxTerm::ResourceWildcard);
            *machine = SyntaxTerm::IntegerContext(Box::new(literal));
        } else if matches!(self.known_type(machine), Some(ClickType::Program(ty)) if ty.is_c_integer())
            || matches!(machine, SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
                if crate::kernel::MachineIntegerType::from_program_type(value.program_type()).is_some())
        {
            let operand = std::mem::replace(machine, SyntaxTerm::ResourceWildcard);
            *machine = SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![operand].into(),
            };
        }
    }

    /// At a parameter, ordering is ordering of the mathematical readings.
    /// Retain equality at T for congruence and substitution. A numeral in
    /// either position takes T, so it must fit even the smallest instance.
    pub(super) fn word_comparison(
        &self,
        left: &mut SyntaxTerm,
        operator: ComparisonOperator,
        right: &mut SyntaxTerm,
    ) -> Result<(), ClickError> {
        // Native comparisons already convert an int32 literal to the
        // other operand's 128-bit format. Give a larger bare numeral the
        // same context here, before it can default to int64 or uint64.
        // A suffix or explicit annotation keeps its own type.
        let large = |term: &SyntaxTerm| matches!(term, SyntaxTerm::IntegerLiteral(n) if n.parse::<i32>().is_err());
        let wide = ClickType::Program(InterfaceType::UInt128);
        if large(left) && self.word_operand_type(right).as_ref() == Some(&wide) {
            return self.check_calculation(left, &wide);
        }
        if large(right) && self.word_operand_type(left).as_ref() == Some(&wide) {
            return self.check_calculation(right, &wide);
        }
        if self.variables.borrow().type_bounds.is_empty() {
            return Ok(());
        }
        let bound = |value: &SyntaxTerm| match self.word_operand_type(value) {
            Some(ClickType::Parameter(name)) if self.is_word_parameter(&name) => Some(name),
            _ => None,
        };
        let a = bound(left);
        let b = bound(right);
        match (a, b) {
            (Some(a), Some(b)) if a == b => {}
            (Some(name), None) if integer_inference::is_bare_numeral(right) => {
                self.check_calculation(right, &ClickType::Parameter(name))?
            }
            (None, Some(name)) if integer_inference::is_bare_numeral(left) => {
                self.check_calculation(left, &ClickType::Parameter(name))?
            }
            _ => return Ok(()),
        }
        if !matches!(
            operator,
            ComparisonOperator::Equal | ComparisonOperator::NotEqual
        ) {
            for value in [left, right] {
                let word = std::mem::replace(value, SyntaxTerm::ResourceWildcard);
                *value = SyntaxTerm::Call {
                    name: "to_integer".to_owned(),
                    arguments: vec![word].into(),
                };
            }
        }
        Ok(())
    }

    /// An unapplied side of a comparison takes the other side's type.
    pub(super) fn resolve_comparison(
        &self,
        left: &mut SyntaxTerm,
        right: &mut SyntaxTerm,
    ) -> Result<(), ClickError> {
        if !self.declarations.generic_datatypes {
            return Ok(());
        }
        if self.pending(left) {
            if let Some(expected) = self.known_type(right) {
                self.push_expected(left, &expected)?;
            }
        } else if self.pending(right)
            && let Some(expected) = self.known_type(left)
        {
            self.push_expected(right, &expected)?;
        }
        Ok(())
    }

    /// The types of a match arm's bindings, when the scrutinee's type is
    /// known; an unknown binding shadows whatever the name meant outside.
    pub(super) fn arm_binding_types(
        &self,
        scrutinee: Option<&ClickType>,
        arm: &AlgebraicMatchArm,
    ) -> Vec<Option<ClickType>> {
        self.variant_binding_types(scrutinee, &arm.variant, arm.bindings.len())
    }

    /// The types of a proof `match` or `induct` arm's bindings.
    pub(super) fn proof_arm_binding_types(
        &self,
        scrutinee: Option<&ClickType>,
        arm: &ProofInductionArm,
    ) -> Vec<Option<ClickType>> {
        self.variant_binding_types(scrutinee, &arm.variant, arm.bindings.len())
    }

    /// The type of the scrutinee of a proof `match`.
    pub(super) fn scrutinee_type(&self, scrutinee: &SyntaxTerm) -> Option<ClickType> {
        self.known_type(scrutinee)
    }

    fn variant_binding_types(
        &self,
        scrutinee: Option<&ClickType>,
        variant: &str,
        arity: usize,
    ) -> Vec<Option<ClickType>> {
        let unknown = || vec![None; arity];
        // A program enum carries its fully applied logical type. Use the
        // same substitution as a logical match, also for nested proof arms.
        let application = scrutinee.and_then(|ty| {
            constructor_application(ty).or_else(|| {
                AlgebraicTypeApplication::of_enum_interface_type(ty.interface_type()?)
                    .map(Cow::Owned)
            })
        });
        let Some(application) = application else {
            return unknown();
        };
        let Some(definition) = self.declarations.datatypes.get(&application.name) else {
            return unknown();
        };
        let Some(fields) = self.variant_fields(definition, variant, arity) else {
            return unknown();
        };
        fields
            .iter()
            .map(|field| instantiate_field_type(definition, &application, field).ok())
            .collect()
    }

    /// Restore lexical bindings together, including on an expansion error.
    pub(super) fn with_scope<T>(&self, body: impl FnOnce() -> T) -> T {
        let scope = self.variables.borrow().clone();
        let result = body();
        self.restore(scope);
        result
    }

    /// Bind each of `names` to its type for the scope `body` expands,
    /// then restore what the names meant outside.
    pub(super) fn with_bindings<T, N: Clone + Into<SurfaceBinder>>(
        &self,
        names: &[N],
        types: Vec<Option<ClickType>>,
        body: impl FnOnce() -> T,
    ) -> T {
        self.with_scope(|| {
            for (name, click_type) in names.iter().zip(types) {
                let _ = self.bind(name.clone(), click_type);
            }
            body()
        })
    }

    /// The type of `expression` for a `let` binding it initializes.
    pub(super) fn binding_type(&self, expression: &SyntaxTerm) -> Option<ClickType> {
        self.operand_type(expression)
    }
}

/// `click_type` with the signature's own type parameters replaced, or
/// `None` while one of them is still unknown. Any other type parameter is
/// the enclosing declaration's own and stays as it is.
fn instantiate(
    click_type: &ClickType,
    parameters: &[String],
    substitution: &TypeSubstitution,
) -> Option<ClickType> {
    match click_type {
        ClickType::Parameter(name) if parameters.contains(name) => substitution.get(name).cloned(),
        // `Slice<T>` is the slice of `T`'s argument, as `subslice<T>`'s
        // result is: never the declaration's own `Slice<T>`.
        ClickType::Program(InterfaceType::Pointer(
            interned!(InterfaceType::Slice(interned!(InterfaceType::Parameter(
                name
            )))),
        )) if parameters.iter().any(|parameter| parameter == name.name()) => {
            let element = substitution.get(name.name())?;
            crate::surface::generics::slice_of_element(element).map(ClickType::Program)
        }
        ClickType::Algebraic(application) => Some(ClickType::Algebraic(AlgebraicTypeApplication {
            rigid: application.rigid,
            name: application.name.clone(),
            arguments: application
                .arguments
                .iter()
                .map(|argument| instantiate(argument, parameters, substitution))
                .collect::<Option<Vec<_>>>()?,
        })),
        other => Some(other.clone()),
    }
}

/// The refusal for a constructor whose type arguments nothing fixed.
pub(in crate::surface) fn unapplied_constructor_message(
    datatype: &str,
    variant: &str,
    type_parameters: &[String],
) -> String {
    if crate::surface::tuples::arity(datatype).is_some() {
        return "cannot infer the type of a tuple: neither its components nor the type its \
                position expects fix every component's type; give it one, as in \
                `let t: (int32, int32) = (1, 2); ...`"
            .to_string();
    }
    let parameters = type_parameters.join(", ");
    format!(
        "cannot infer the type arguments of `{datatype}::{variant}`: neither its arguments nor the type its position expects fix `{parameters}`; write them, as in `{datatype}<...>::{variant}`"
    )
}

/// The data pointer and length a slice built from its parts was built
/// with: a `slice::from_raw_parts(p, n)` call.
fn slice_parts(receiver: &SyntaxTerm) -> Option<(&SyntaxTerm, &SyntaxTerm)> {
    match receiver {
        SyntaxTerm::Call { name, arguments }
            if matches!(
                name.as_str(),
                "slice::from_raw_parts" | crate::surface::RUST_SLICE_FROM_RAW_PARTS
            ) =>
        {
            match arguments.as_slice() {
                [pointer, length] => Some((pointer, length)),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A `str` method on `receiver`, a string slice (`design/rust-slice-values.md`,
/// "String slices"): `len()` and `as_ptr()` are its components and
/// `as_bytes()` its bytes as a byte slice. `None` for any other method,
/// including an index, which Rust's `str` has not.
fn str_method(receiver: SyntaxTerm, method: &str, arguments: &[SyntaxTerm]) -> Option<SyntaxTerm> {
    let name = match (method, arguments) {
        ("len", []) => crate::surface::RUST_STR_LEN,
        ("as_ptr", []) => crate::surface::RUST_STR_AS_PTR,
        ("as_bytes", []) => crate::surface::RUST_STR_AS_BYTES,
        _ => return None,
    };
    Some(SyntaxTerm::Call {
        name: name.to_string(),
        arguments: vec![receiver].into(),
    })
}

/// A slice method on `receiver`, a slice (`design/rust-slice-values.md`):
/// `len()` and `as_ptr()` are its components, `[i]` a read through its data
/// pointer, and a range index the subslice `slice::subslice(receiver, a,
/// b)`.
fn slice_method(
    receiver: SyntaxTerm,
    method: &str,
    arguments: Vec<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let call = |name: &str, arguments| SyntaxTerm::Call {
        name: name.to_string(),
        arguments,
    };
    // A constructed slice's components are its data and its length, so a
    // method on one reads them as written.
    let (pointer, length) = match slice_parts(&receiver) {
        Some((pointer, length)) => (pointer.clone(), length.clone()),
        None => (
            call(
                crate::surface::RUST_SLICE_AS_PTR,
                vec![receiver.clone()].into(),
            ),
            call(
                crate::surface::RUST_SLICE_LEN,
                vec![receiver.clone()].into(),
            ),
        ),
    };
    // A bound is a `usize`, as in Rust.
    let usize_bound = |bound: SyntaxTerm| match &bound {
        SyntaxTerm::IntegerLiteral(text) => text
            .parse::<u64>()
            .map(|value| {
                SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint64_literal(
                    value,
                ))
            })
            .unwrap_or(bound),
        _ => bound,
    };
    let (start, end) = match (method, arguments.as_slice()) {
        ("len", []) => return Some(length),
        ("as_ptr", []) => return Some(pointer),
        ("[]", [index]) => {
            return Some(SyntaxTerm::Index(
                Box::new(pointer),
                Box::new(index.clone()),
            ));
        }
        ("[..]", []) => (None, None),
        ("[a..]", [start]) => (Some(usize_bound(start.clone())), None),
        ("[..b]", [end]) => (None, Some(usize_bound(end.clone()))),
        ("[a..b]", [start, end]) => (
            Some(usize_bound(start.clone())),
            Some(usize_bound(end.clone())),
        ),
        _ => return None,
    };
    let zero = SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint64_literal(0));
    Some(call(
        crate::surface::RUST_SUBSLICE,
        vec![receiver, start.unwrap_or(zero), end.unwrap_or(length)].into(),
    ))
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/validation/constructor_inference.rs");
}
