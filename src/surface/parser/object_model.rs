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

/// One abstract resource identifies the object across a Rust trait's
/// implementations or a C++ class hierarchy. Its key is an opaque pointer.
/// The receiver and each memory access retain their own declared pointee.
pub(super) fn object_declaration(object: &ObjectModel, position: &SourcePosition) -> Vec<Spanned> {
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
    tokens.extend(at(
        position,
        vec![
            Token::LParen,
            ident("object"),
            Token::Colon,
            ident(UNTYPED_POINTER_TYPE),
            Token::RParen,
            Token::LBrace,
        ],
    ));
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

fn instance_clause(verb: &str, family: Vec<Spanned>, position: &SourcePosition) -> Vec<Spanned> {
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

fn memory_clause(verb: &str, position: &SourcePosition) -> Vec<Spanned> {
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

/// Each identifier of `map` not after a `.`, renamed.
pub(super) fn rename(clause: &[Spanned], map: &BTreeMap<String, String>) -> Vec<Spanned> {
    clause
        .iter()
        .enumerate()
        .map(|(index, (token, position))| match token {
            Token::Ident(name)
                if map.contains_key(name)
                    && !matches!(
                        index.checked_sub(1).map(|before| &clause[before].0),
                        Some(Token::Dot)
                    ) =>
            {
                (Token::Ident(map[name].clone()), position.clone())
            }
            _ => (token.clone(), position.clone()),
        })
        .collect()
}

/// Language-specific spelling of the receiver, its object resource, and
/// the loan that keeps the caller's memory available for shared access.
pub(super) struct ObjectCoercion<'a> {
    pub(super) position: &'a SourcePosition,
    pub(super) receiver: &'a str,
    pub(super) family: Vec<Spanned>,
    pub(super) held: &'a [(String, Vec<Spanned>)],
    pub(super) loan: Token,
    pub(super) loan_type: Vec<Spanned>,
    /// Names the resource that checks what the definitions read. No source
    /// identifier can spell it.
    pub(super) state: String,
}

impl ObjectCoercion<'_> {
    pub(super) fn contracts<'a>(
        self,
        head: impl Fn(crate::kernel::ReferenceBindingKind) -> Vec<Spanned>,
        definitions: impl Iterator<Item = (&'a str, &'a [Spanned])> + Clone,
        shared_return: impl Fn(Vec<Spanned>) -> Vec<Spanned>,
    ) -> Vec<Spanned> {
        use crate::kernel::ReferenceBindingKind;
        let Self {
            position,
            receiver,
            family,
            held,
            loan,
            loan_type,
            state,
        } = self;
        let receiver = BTreeMap::from([(receiver.to_owned(), "object".to_string())]);
        let resources = |verb: &str, returning_shared: bool| {
            let mut tokens = Vec::new();
            for (name, resource) in held {
                tokens.extend(at(position, vec![ident(verb), ident(name), Token::Colon]));
                let resource = rename(resource, &receiver);
                tokens.extend(if returning_shared {
                    shared_return(resource)
                } else {
                    resource
                });
                tokens.push((Token::Semicolon, position.clone()));
            }
            tokens
        };
        let instance = |verb: &str| instance_clause(verb, family.clone(), position);
        let memory = |verb: &str| memory_clause(verb, position);
        let release_fields = |tokens: &mut Vec<Spanned>| {
            for (function, definition) in definitions.clone() {
                tokens.extend(at(position, vec![ident("ensures"), Token::LParen]));
                tokens.extend(rename(definition, &receiver));
                tokens.extend(at(
                    position,
                    vec![
                        Token::RParen,
                        Token::EqualEqual,
                        ident("old"),
                        Token::LParen,
                    ],
                ));
                tokens.extend(field_read(None, function, position));
                tokens.extend(at(position, vec![Token::RParen, Token::Semicolon]));
            }
        };
        // The object holds a definition's value while the caller cannot reach
        // the memory the binding takes, so a definition may read only that
        // memory. This resource owns it, and the check that a resource's facts
        // read memory its body covers applies to each definition.
        let mut tokens = at(
            position,
            vec![
                ident("resource"),
                ident(&state),
                Token::LParen,
                ident("object"),
                Token::Colon,
            ],
        );
        tokens.extend(loan_type.iter().cloned());
        tokens.extend(at(position, vec![Token::RParen, Token::LBrace]));
        tokens.extend(memory("owns"));
        tokens.extend(resources("owns", false));
        for (_, definition) in definitions.clone() {
            let definition = rename(definition, &receiver);
            tokens.extend(at(position, vec![ident("fact"), Token::LParen]));
            tokens.extend(definition.iter().cloned());
            tokens.extend(at(
                position,
                vec![Token::RParen, Token::EqualEqual, Token::LParen],
            ));
            tokens.extend(definition);
            tokens.extend(at(position, vec![Token::RParen, Token::Semicolon]));
        }
        tokens.push((Token::RBrace, position.clone()));
        tokens.extend(head(ReferenceBindingKind::AcquireMutable));
        tokens.extend(memory("consumes"));
        tokens.extend(resources("consumes", false));
        tokens.extend(instance("produces"));
        for (function, definition) in definitions.clone() {
            tokens.push((ident("ensures"), position.clone()));
            tokens.extend(field_read(None, function, position));
            tokens.extend(at(
                position,
                vec![
                    Token::EqualEqual,
                    ident("old"),
                    Token::LParen,
                    Token::LParen,
                ],
            ));
            tokens.extend(rename(definition, &receiver));
            tokens.extend(at(
                position,
                vec![Token::RParen, Token::RParen, Token::Semicolon],
            ));
        }
        tokens.push((Token::RBrace, position.clone()));
        tokens.extend(head(ReferenceBindingKind::ReleaseMutable));
        tokens.extend(instance("consumes"));
        tokens.extend(memory("produces"));
        tokens.extend(resources("produces", false));
        release_fields(&mut tokens);
        tokens.push((Token::RBrace, position.clone()));
        // Where the reference is shared, the memory stays the caller's, lent to
        // a resource the pack produces beside the object: while the callee holds
        // the object nothing changes the memory or hands it over again, so the
        // caller keeps every field. The unpack gives both up.
        let loan_clause = |verb: &str, from_view: bool| {
            let mut clause = vec![
                ident(verb),
                loan.clone(),
                Token::LParen,
                ident("object"),
                Token::RParen,
            ];
            if from_view {
                clause.extend([ident("from"), Token::SharedObjectView]);
            }
            clause.push(Token::Semicolon);
            at(position, clause)
        };
        tokens.extend(at(
            position,
            vec![
                ident("resource"),
                loan.clone(),
                Token::LParen,
                ident("object"),
                Token::Colon,
            ],
        ));
        tokens.extend(loan_type);
        tokens.extend(at(
            position,
            vec![
                Token::RParen,
                Token::LBrace,
                ident("views"),
                Token::Star,
                ident("object"),
                Token::Semicolon,
                Token::RBrace,
            ],
        ));
        tokens.extend(head(ReferenceBindingKind::AcquireShared));
        tokens.extend(at(
            position,
            vec![
                ident("views"),
                Token::Star,
                ident("object"),
                ident("as"),
                Token::SharedObjectView,
                Token::Semicolon,
            ],
        ));
        tokens.extend(resources("consumes", false));
        tokens.extend(loan_clause("produces", true));
        tokens.extend(instance("produces"));
        // A definition reading a consumed resource reads it at entry.
        let entry = if held.is_empty() {
            Vec::new()
        } else {
            vec![ident("old")]
        };
        for (function, definition) in definitions.clone() {
            tokens.push((ident("ensures"), position.clone()));
            tokens.extend(field_read(None, function, position));
            tokens.push((Token::EqualEqual, position.clone()));
            tokens.extend(at(position, entry.clone()));
            tokens.push((Token::LParen, position.clone()));
            tokens.extend(rename(definition, &receiver));
            tokens.extend(at(position, vec![Token::RParen, Token::Semicolon]));
        }
        tokens.push((Token::RBrace, position.clone()));
        tokens.extend(head(ReferenceBindingKind::ReleaseShared));
        tokens.extend(loan_clause("consumes", false));
        tokens.extend(instance("consumes"));
        tokens.extend(resources("produces", true));
        if !held.is_empty() {
            release_fields(&mut tokens);
        }
        tokens.push((Token::RBrace, position.clone()));
        tokens
    }
}
