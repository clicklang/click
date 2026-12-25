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
        while self.peek_ident() == Some("function") {
            let operation = self.parse_click_function_definition(Some((&name, &parameter)))?;
            let (_, slot) = operation.name().split_once("::").unwrap();
            if !slots.insert(slot.to_owned()) {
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
            operations: slots,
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
        let functions = self.bound_members.take().unwrap().operations;
        self.expect(Token::RBrace)?;
        catalog.declare(
            name,
            bounds::Bound {
                parameter,
                parents,
                functions,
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
        let name = self.expect_ident("instance bound")?;
        if bounds::builtin(&name) && (!self.library_primitives || name == "Packable") {
            return Err(self.error(format!(
                "cannot declare an instance of built-in bound `{name}`"
            )));
        }
        if self.peek() != Some(&Token::LessThan) {
            return Err(self.error("expected a concrete type in `instance Bound<Type>`"));
        }
        let mut types = self.parse_type_arguments(true)?;
        if types.len() != 1 {
            return Err(self.error("a bound takes one concrete type argument"));
        }
        self.expect(Token::LBrace)?;
        let mut functions = BTreeMap::new();
        while self.peek_ident() == Some("function") {
            self.position += 1;
            let slot = self.expect_ident("operation name")?;
            self.expect(Token::Equal)?;
            let implementation = self.expect_reference_name("implementation name")?;
            self.expect(Token::Semicolon)?;
            if functions.insert(slot.clone(), implementation).is_some() {
                return Err(self.error(format!("duplicate binding for `{name}::{slot}`")));
            }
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
                functions,
                laws,
                sealed_after: None,
                ty: types.pop().unwrap(),
                at: bounds::InstanceSite(at),
            },
        )
    }
}

// A bound qualifier is a lexical name. Join it before constructor and
// library recognition so F::value<T>(x) has the ordinary generic-call AST.
// Retain the source position of the first token, as for a library path.
pub(super) fn qualify(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    imported: &BTreeSet<String>,
) -> (Vec<Token>, Vec<SourcePosition>) {
    let mut local = BTreeSet::from(["IntRange".to_owned(), "uintn".to_owned(), "intn".to_owned()]);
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
    if local.len() == 3
        && imported.is_empty()
        && !tokens
            .iter()
            .any(|token| matches!(token, Token::Ident(name) if local.contains(name)))
    {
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
            && (local.contains(owner) || imported.contains(owner))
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
