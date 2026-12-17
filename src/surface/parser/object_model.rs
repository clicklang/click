//! Resource declarations and preservation clauses shared by Rust trait
//! objects and C++ class objects.
use super::*;

pub(super) type Spanned = (Token, SourcePosition);

#[derive(Clone)]
pub(super) struct ObjectModel {
    pub(super) family: String,
    pub(super) arguments: Vec<String>,
    /// None for an instance whose generic block declares the resource.
    pub(super) declares: Option<Vec<String>>,
    pub(super) functions: Vec<(String, Vec<Spanned>)>,
    pub(super) methods: BTreeMap<String, Interface>,
}

impl ObjectModel {
    pub(super) fn resource_instance(&self) -> Option<(&str, &[String])> {
        (!self.arguments.is_empty()).then_some((self.family.as_str(), self.arguments.as_slice()))
    }

    pub(super) fn import_methods(&mut self, other: &Self) {
        self.methods.extend(other.methods.clone());
    }
}

#[derive(Clone)]
pub(super) struct Interface {
    pub(super) parameters: Vec<String>,
    pub(super) clauses: Vec<Vec<Spanned>>,
}

/// The source selector for the modeled resource belonging to a receiver.
pub(super) const OBJECT_RESOURCE: &str = "object_resource";

pub(super) fn object_resource(parameter: Option<&str>, position: &SourcePosition) -> Vec<Spanned> {
    let mut tokens = vec![ident(OBJECT_RESOURCE), Token::LParen];
    tokens.extend(parameter.map(ident));
    tokens.push(Token::RParen);
    at(position, tokens)
}

pub(super) fn object_resource_spelling(parameter: Option<&str>) -> String {
    format!("{OBJECT_RESOURCE}({})", parameter.unwrap_or_default())
}

pub(super) fn mark_refinement(clause: &mut Vec<Spanned>, origin: RefinementClaimOrigin) {
    clause.insert(
        1,
        (
            Token::RefinementClaim(std::sync::Arc::new(origin)),
            clause[0].1.clone(),
        ),
    );
}

pub(super) fn at(position: &SourcePosition, tokens: Vec<Token>) -> Vec<Spanned> {
    tokens
        .into_iter()
        .map(|token| (token, position.clone()))
        .collect()
}

pub(super) fn ident(word: &str) -> Token {
    Token::Ident(word.to_string())
}

/// The handle read `object_resource(x).f`.
pub(super) fn field_read(
    parameter: Option<&str>,
    function: &str,
    position: &SourcePosition,
) -> Vec<Spanned> {
    let mut tokens = object_resource(parameter, position);
    tokens.extend(at(position, vec![Token::Dot, ident(function)]));
    tokens
}

pub(super) fn object_declaration(
    object: &ObjectModel,
    position: &SourcePosition,
    pointer_type: impl IntoIterator<Item = Token>,
) -> Vec<Spanned> {
    let Some(parameters) = &object.declares else {
        return Vec::new();
    };
    let mut tokens = at(
        position,
        vec![ident("abstract"), ident("resource"), ident(&object.family)],
    );
    if !parameters.is_empty() {
        tokens.push((Token::LessThan, position.clone()));
        for (index, parameter) in parameters.iter().enumerate() {
            if index > 0 {
                tokens.push((Token::Comma, position.clone()));
            }
            tokens.push((ident(parameter), position.clone()));
        }
        tokens.push((Token::GreaterThan, position.clone()));
    }
    let mut head = vec![Token::LParen, ident("object"), Token::Colon];
    head.extend(pointer_type);
    head.extend([Token::RParen, Token::LBrace]);
    tokens.extend(at(position, head));
    for (function, result) in &object.functions {
        tokens.extend(at(
            position,
            vec![ident("field"), ident(function), Token::Colon],
        ));
        tokens.extend(result.iter().cloned());
        tokens.extend(at(position, vec![Token::Semicolon]));
    }
    tokens.extend(at(position, vec![Token::RBrace]));
    tokens
}

pub(super) fn preservation_clause(
    position: &SourcePosition,
    function: &str,
    definition: &[Spanned],
) -> (Vec<Spanned>, Vec<Spanned>) {
    let mut clause = at(position, vec![ident("ensures"), Token::LParen]);
    clause.extend(definition.iter().cloned());
    clause.extend(at(
        position,
        vec![
            Token::RParen,
            Token::EqualEqual,
            ident("old"),
            Token::LParen,
            Token::LParen,
        ],
    ));
    clause.extend(definition.iter().cloned());
    clause.extend(at(position, vec![Token::RParen, Token::RParen]));
    let mut inherited = clause.clone();
    mark_refinement(
        &mut inherited,
        RefinementClaimOrigin::Preserves {
            member: function.to_owned(),
            position: definition
                .first()
                .map_or_else(|| position.clone(), |(_, source)| source.clone()),
        },
    );
    (clause, inherited)
}

pub(super) fn instance_clause(
    verb: &str,
    family: Vec<Spanned>,
    position: &SourcePosition,
) -> Vec<Spanned> {
    let mut tokens = at(position, vec![ident(verb)]);
    tokens.extend(object_resource(None, position));
    tokens.push((Token::Colon, position.clone()));
    tokens.extend(family);
    tokens.extend(at(
        position,
        vec![
            Token::LParen,
            ident("object"),
            Token::RParen,
            Token::Semicolon,
        ],
    ));
    tokens
}

pub(super) fn memory_clause(verb: &str, position: &SourcePosition) -> Vec<Spanned> {
    at(
        position,
        vec![ident(verb), Token::Star, ident("object"), Token::Semicolon],
    )
}

/// Own the receiver resource and preserve its model fields for shared access.
pub(super) fn object_clauses(
    holder: &str,
    object: &ObjectModel,
    family: Vec<Spanned>,
    address_of: bool,
    kept: bool,
    position: &SourcePosition,
) -> (Vec<Spanned>, Vec<Spanned>) {
    let mut owns = at(position, vec![ident("owns")]);
    owns.extend(object_resource(Some(holder), position));
    owns.push((Token::Colon, position.clone()));
    owns.extend(family);
    owns.push((Token::LParen, position.clone()));
    if address_of {
        owns.push((Token::Amp, position.clone()));
    }
    owns.extend(at(
        position,
        vec![ident(holder), Token::RParen, Token::Semicolon],
    ));
    let mut keeps = Vec::new();
    for (function, _) in object.functions.iter().filter(|_| kept) {
        keeps.extend(at(position, vec![ident("ensures")]));
        keeps.extend(field_read(Some(holder), function, position));
        keeps.extend(at(
            position,
            vec![Token::EqualEqual, ident("old"), Token::LParen],
        ));
        keeps.extend(field_read(Some(holder), function, position));
        keeps.extend(at(position, vec![Token::RParen, Token::Semicolon]));
    }
    (owns, keeps)
}
