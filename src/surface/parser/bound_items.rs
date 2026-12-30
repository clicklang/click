use super::*;

#[derive(Clone)]
pub(super) struct Members {
    pub owner: String,
    pub parameter: String,
    pub operations: TypeBound,
}

impl Parser {
    pub(super) fn parse_bound(
        &mut self,
        catalog: &mut bounds::Catalog,
        functions: &mut Vec<ClickFunctionDefinition>,
        predicates: &mut Vec<PredicateDefinition>,
        theorems: &mut Vec<TheoremDefinition>,
    ) -> Result<(), ClickError> {
        self.expect_ident_spelling("bound")?;
        let name = self.expect_ident("bound name")?;
        if bounds::builtin(&name) && (!self.library_primitives || name == "Packable") {
            return Err(self.error(format!("cannot redefine built-in bound `{name}`")));
        }
        self.expect(Token::LessThan)?;
        let parameter = self.expect_ident("bound type parameter")?;
        self.expect(Token::GreaterThan)?;
        let mut parents = TypeBound::new();
        if self.peek_ident() == Some("extends") {
            self.position += 1;
            loop {
                let parent = self.expect_ident("parent bound")?;
                if !parents.insert(parent.clone()) {
                    return Err(self.error(format!("duplicate parent `{parent}` of `{name}`")));
                }
                self.expect(Token::LessThan)?;
                self.expect_ident_spelling(&parameter)?;
                self.expect(Token::GreaterThan)?;
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
        }
        self.expect(Token::LBrace)?;
        if names::is_library_qualifier(&name)
            || self.symbols.declares(names::DeclarationKind::Enum, &name)
        {
            return Err(self.error(format!(
                "bound `{name}` conflicts with a type or library qualifier"
            )));
        }
        self.object_models.bound_names.insert(name.clone());
        let mut slots = TypeBound::new();
        let mut predicate_slots = BTreeMap::new();
        while matches!(self.peek_ident(), Some("function" | "predicate")) {
            if self.peek_ident() == Some("predicate") {
                let predicate = self.parse_predicate_definition(Some((&name, &parameter)))?;
                let (_, slot) = predicate.name().split_once("::").unwrap();
                if slots.contains(slot) || predicate_slots.contains_key(slot) {
                    return Err(self.error(format!("duplicate operation `{name}::{slot}`")));
                }
                let value = FunctionEntry::Template(Box::new(predicate.opaque_observation()));
                predicate_slots.insert(slot.to_owned(), std::sync::Arc::new(value));
                predicates.push(predicate);
                continue;
            }
            let operation = self.parse_click_function_definition(Some((&name, &parameter)))?;
            let (_, slot) = operation.name().split_once("::").unwrap();
            if predicate_slots.contains_key(slot) || !slots.insert(slot.to_owned()) {
                return Err(self.error(format!("duplicate operation `{name}::{slot}`")));
            }
            if operation
                .parameters
                .iter()
                .any(|p| !value_type(p.click_type()) || parameter_carries_click_memory_state(p))
                || !value_type(operation.return_type())
            {
                return Err(self.error(format!(
                    "operation `{name}::{slot}` requires a pure value signature"
                )));
            }
            functions.push(operation);
        }
        self.bound_members = Some(Members {
            owner: name.clone(),
            parameter: parameter.clone(),
            operations: slots
                .iter()
                .chain(predicate_slots.keys())
                .cloned()
                .collect(),
        });
        let mut laws = TypeBound::new();
        while self.peek_ident() == Some("law") {
            let law = self.parse_theorem_definition(Some((&name, &parameter)))?;
            let (_, slot) = law.name().split_once("::").unwrap();
            if self
                .bound_members
                .as_ref()
                .unwrap()
                .operations
                .contains(slot)
                || !laws.insert(slot.to_owned())
            {
                return Err(self.error(format!("duplicate member `{name}::{slot}`")));
            }
            theorems.push(law);
        }
        self.bound_members = None;
        self.expect(Token::RBrace)?;
        catalog.declare(
            name,
            bounds::Bound {
                parameter,
                parents,
                functions: slots,
                predicates: predicate_slots,
                laws,
            },
        )
    }

    pub(super) fn parse_instance(
        &mut self,
        catalog: &mut bounds::Catalog,
    ) -> Result<(), ClickError> {
        let at = self.here();
        self.expect_ident_spelling("instance")?;
        let (type_parameters, type_bounds) = self.parse_click_type_parameters()?;
        let name = self.expect_ident("instance bound")?;
        generics::validate_type_parameter_list("instance", &name, &type_parameters)?;
        if bounds::builtin(&name) && (!self.library_primitives || name == "Packable") {
            return Err(self.error(format!(
                "cannot declare an instance of built-in bound `{name}`"
            )));
        }
        if self.peek() != Some(&Token::LessThan) {
            return Err(self.error("expected a concrete type in `instance Bound<Type>`"));
        }
        let outer = self.names.replace(
            NameKind::TypeParameter,
            type_parameters.iter().cloned().collect(),
        );
        let parsed = self.parse_type_arguments(true);
        self.names.replace(NameKind::TypeParameter, outer);
        let mut types = parsed?;
        if types.len() != 1 {
            return Err(self.error("a bound takes one concrete type argument"));
        }
        if !type_parameters.is_empty() {
            // One constructor determines the instance. Its argument slots
            // supply exactly the evidence used by an implementation. No
            // overlap search, repeated variables or nested patterns.
            if !matches!(&types[0], ClickType::Algebraic(app) if
                app.arguments.len() == type_parameters.len() &&
                app.arguments.iter().zip(&type_parameters).all(|(t,p)| matches!(t, ClickType::Parameter(q) if q == p)))
            {
                return Err(self.error(
                    "a generic instance requires one datatype applied to its distinct parameters in declaration order"
                ));
            }
        }
        self.expect(Token::LBrace)?;
        let mut functions = BTreeMap::new();
        let mut predicates = BTreeMap::new();
        while let Some(kind @ ("function" | "predicate")) = self.peek_ident() {
            let predicate = kind == "predicate";
            self.position += 1;
            let slot = self.expect_ident("operation name")?;
            self.expect(Token::Equal)?;
            let implementation = if predicate
                && self.peek_ident() == Some("requires")
                && self.peek_next() == Some(&Token::LParen)
            {
                self.position += 2;
                let operation =
                    if self.verifies_rust() && self.peek_next() == Some(&Token::ColonColon) {
                        self.expect_rust_path_name("operation name")?
                    } else if self.verifies_cpp() && self.peek_next() == Some(&Token::ColonColon) {
                        self.parse_cpp_declarator(false)?.name
                    } else {
                        self.expect_c_declaration_ident("operation name")?
                    };
                self.expect(Token::RParen)?;
                if !type_parameters.is_empty() {
                    return Err(self.error("requires(operation) needs a concrete program contract"));
                }
                catalog.bind_preconditions(&name, &slot, &types[0], operation)
            } else {
                self.expect_reference_name("implementation name")?
            };
            self.expect(Token::Semicolon)?;
            if functions.contains_key(&slot) || predicates.contains_key(&slot) {
                return Err(self.error(format!("duplicate binding for `{name}::{slot}`")));
            }
            let bindings = if predicate {
                &mut predicates
            } else {
                &mut functions
            };
            bindings.insert(slot, implementation);
        }
        let mut laws = BTreeMap::new();
        while self.peek_ident() == Some("law") {
            self.position += 1;
            let slot = self.expect_ident("law name")?;
            self.expect(Token::Equal)?;
            let proof = self.expect_reference_name("proof theorem")?;
            self.expect(Token::Semicolon)?;
            if laws.insert(slot.clone(), proof).is_some() {
                return Err(self.error(format!("duplicate binding for `{name}::{slot}`")));
            }
        }
        self.expect(Token::RBrace)?;
        catalog.insert(
            name,
            bounds::Instance {
                type_parameters,
                type_bounds,
                functions,
                predicates,
                laws,
                sealed_after: None,
                ty: types.pop().unwrap(),
                at: bounds::InstanceSite(at),
            },
        )
    }
}

// A bound qualifier is a lexical name. Join it before constructor
// recognition so F::value<T>(x) has the ordinary generic-call AST.
// Retain the source position of the first token, as for a library path.
pub(super) fn qualify(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    in_scope: impl Fn(&str) -> bool,
) -> (Vec<Token>, Vec<SourcePosition>) {
    let mut local = BTreeSet::new();
    let mut depth = 0usize;
    for (i, token) in tokens.iter().enumerate() {
        match token {
            Token::LBrace | Token::LParen | Token::LBracket => depth += 1,
            Token::RBrace | Token::RParen | Token::RBracket => depth = depth.saturating_sub(1),
            Token::Ident(keyword) if depth == 0 && keyword == "bound" => {
                if let Some([Token::Ident(name), Token::LessThan]) = tokens.get(i + 1..i + 3) {
                    local.insert(name.clone());
                }
            }
            _ => {}
        }
    }
    let recognized = |owner: &str| local.contains(owner) || in_scope(owner);
    if !tokens.windows(3).any(|window| {
        matches!(window,
        [Token::Ident(owner), Token::ColonColon, Token::Ident(_)] if recognized(owner))
    }) {
        return (tokens, positions);
    }
    crate::instrumentation::record_deterministic_work(tokens.len());
    let mut joined = Vec::with_capacity(tokens.len());
    let mut sources = Vec::with_capacity(tokens.len());
    let mut index = 0;
    while index < tokens.len() {
        sources.push(positions[index].clone());
        if let [
            Token::Ident(owner),
            Token::ColonColon,
            Token::Ident(name),
            ..,
        ] = &tokens[index..]
            && recognized(owner)
            && !matches!(
                index.checked_sub(1).map(|i| &tokens[i]),
                Some(Token::Ident(word))
                    if matches!(word.as_str(), "function" | "theorem" | "law" | "predicate" | "resource")
            )
        {
            joined.push(Token::Ident(format!("{owner}::{name}")));
            index += 3;
        } else {
            joined.push(tokens[index].clone());
            index += 1;
        }
    }
    (joined, sources)
}

pub(super) fn value_type(ty: &ClickType) -> bool {
    match ty {
        ClickType::Parameter(_) | ClickType::Integer | ClickType::Algebraic(_) => true,
        ClickType::Program(p) => p.to_kernel_type().is_model_value(),
        _ => false,
    }
}

pub(super) fn member_parameters(owner: &str, parameter: &str) -> (Vec<String>, TypeBounds) {
    (
        vec![parameter.into()],
        TypeBounds::from([(parameter.into(), TypeBound::from([owner.into()]))]),
    )
}
