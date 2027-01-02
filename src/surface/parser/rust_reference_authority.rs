//! Authority that a Rust reference parameter's type grants, written into the
//! sidecar's tokens before it is parsed.
//!
//! In safe Rust, holding `x: &mut T` means holding the only live access path
//! to `*x` for the call, and `x: &T` means reading `*x` while nothing writes
//! it. A function's contract therefore holds that memory without a clause:
//!
//! - `x: &mut T` owns `*x` and `x: &T` views it, for a scalar, an `Option`
//!   of one, a crate enum, or a struct of scalar (or such struct) fields; an
//!   inherent method's `&mut self` and `&self` likewise;
//! - `x: &mut [T]` and `x: &[T]` own or view `x[0..x.len()]`, and
//!   `x: &[T; N]` views `x[0..N]`;
//! - an enum passed by value transfers what the selected variant owns.
//!   A reference grants the corresponding access to the variant's contents
//!   in addition to the slot. Scalar-only variants add no resource.
//! - for a record `R` of scalars, a value `b: Box<R>` moved in consumes
//!   `allocation(b, sizeof(R))` and `*b` from the library's `type Box<T>`.
//!   The record's own resource `R(*b)` is empty. A box moved out produces
//!   the corresponding resources at `result`.
//!
//! The derived clause is exactly the one a sidecar would write, so the callee
//! is still checked against it and every caller still has to hold it.
//!
//! A sidecar that writes its own `owns`, `views`, `consumes` or `produces`
//! clause naming the parameter states that parameter's authority itself, and
//! nothing is derived for it. A narrower clause is a stronger guarantee to
//! the caller, such as `views parent.right` for a field the callee does not
//! write. A clause that exceeds the type is refused: `owns` through a shared
//! reference claims more than `&T` gives.
//!
//! Derive the same authority for a generic function and its instantiated
//! signature. Library instances retain their explicit interfaces. Trait
//! methods and their implementations use the trait-object rule. Explicit
//! `extern` and `contract` declarations keep their written clauses. An
//! `extern` contract is trusted, so one that takes an owning value and has
//! no `consumes` clause taking it is refused: the caller would keep what it
//! moved.

use super::contract_bindings::{Binding, Syntax, bind};
use super::contract_types::ContractType;
use super::rust_trait_objects::{Spanned, at, error_at, ident, is_ident, matching, split_clauses};
use super::rust_type_resources::Ownership;
use super::*;
use crate::languages::interface::RecordLayout;

/// What a reference parameter's type grants.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Referent {
    /// One value, `*x`.
    Value,
    /// One enum slot and the type resource of its contents.
    Enum(Vec<Token>),
    /// A slice's elements, `x[0..x.len()]`.
    Slice,
    /// A fixed array's elements, `x[0..N]`, with the length's tokens.
    Array(Vec<Token>),
}

/// A parameter whose type grants authority over its referent.
struct ReferenceParameter {
    name: String,
    grant: Grant,
    position: SourcePosition,
}

impl ReferenceParameter {
    /// The clauses an `extern` contract still owes for an owning value the
    /// call takes, or none. The caller cannot use the value again, so only a
    /// `consumes` clause settles it. A struct's clauses may name its fields,
    /// and then each owning field has one.
    fn unstated_move(&self, stated: &StatedAuthority<'_>) -> Vec<Spanned> {
        if self.name == "result" || matches!(self.grant, Grant::Reference { .. }) {
            return Vec::new();
        }
        let fields = match &self.grant {
            Grant::Fields { fields, .. } => fields.as_slice(),
            _ => &[],
        };
        let mut named = BTreeSet::new();
        for (clause, at) in stated.takes(&self.name) {
            if let Some((Token::Dot, _)) = clause.get(at + 1) {
                if let Some([(Token::Ident(field), _), (Token::RParen | Token::Comma, _)]) =
                    clause.get(at + 2..at + 4)
                {
                    named.insert(field.as_str());
                }
                continue;
            }
            match &self.grant {
                // `consumes m::S(x);` states nothing for this struct.
                Grant::Fields {
                    owner,
                    folded: false,
                    ..
                } if applies(clause, *at, owner) => {}
                _ => return Vec::new(),
            }
        }
        if fields.is_empty()
            || matches!(self.grant, Grant::Fields { folded: true, .. }) && named.is_empty()
        {
            return clause_for(self);
        }
        let missing = fields
            .iter()
            .filter(|(field, _)| !named.contains(field.as_str()));
        at(&self.position, field_clauses(&self.name, missing))
    }
}

/// Whether the name at `at` is the whole argument of `owner(...)`.
fn applies(clause: &[Spanned], at: usize, owner: &[Token]) -> bool {
    at > owner.len()
        && clause[at - 1].0 == Token::LParen
        && matches!(clause.get(at + 1), Some((Token::RParen, _)))
        && clause[at - 1 - owner.len()..at - 1]
            .iter()
            .map(|(token, _)| token)
            .eq(owner)
}

fn field_clauses<'a>(
    name: &str,
    fields: impl Iterator<Item = &'a (String, Vec<Token>)>,
) -> Vec<Token> {
    let mut tokens = Vec::new();
    for (field, ty) in fields {
        tokens.push(ident("consumes"));
        tokens.extend(ty.iter().cloned());
        tokens.extend([
            Token::LParen,
            ident(name),
            Token::Dot,
            ident(field),
            Token::RParen,
            Token::Semicolon,
        ]);
    }
    tokens
}

/// What a parameter's (or the result's) type grants.
enum Grant {
    /// A reference: `owns` (`&mut`) or `views` (`&`) of its referent.
    Reference { mutable: bool, referent: Referent },
    /// A value moved in or out whose type declares a type resource,
    /// `Box<R>`: the type resource's clauses at the value, consumed from the
    /// caller or produced for it.
    Typed {
        resource: &'static TypeResource,
        arguments: Vec<Vec<Token>>,
    },
    /// A value of a type parameter or of a crate struct moved in or out,
    /// `x: T` or `w: m::Wrap<T>`: what it owns, `T(x)` or `m::Wrap<T>(w)`,
    /// consumed from the caller or produced for it, with the type's tokens.
    /// The type resource writer reads it as nothing where the value owns
    /// nothing, a `Copy` `T` or a struct of scalars.
    Owned { owner: Vec<Token> },
    /// A crate struct an `extern` call takes, with the fields that own
    /// something and their types. `m::S(w)` states them all when `folded`;
    /// a struct with a destructor contract states each at its field.
    Fields {
        owner: Vec<Token>,
        folded: bool,
        fields: Vec<(String, Vec<Token>)>,
    },
}

/// A type resource the library declares, `type Box<T> { owns
/// allocation(self, sizeof(T)); owns *self; }`: what holding a value of the
/// type holds, with `self` the value and the type parameters its arguments.
struct TypeResource {
    arity: usize,
    clauses: Vec<Vec<Part>>,
}

/// A declared type resource has one value slot (self) and one type slot
/// per parameter. Bind all occurrences once, including in sizeof and in
/// recursive ownership clauses. The same clause can be folded into a
/// resource definition or exposed directly as a concrete transfer.
enum Part {
    Type(usize),
    Receiver,
    Owns,
    Fixed(Token),
}

impl TypeResource {
    fn clause(parameters: &[String], source: &[Spanned]) -> Vec<Part> {
        let bindings = bind(source, parameters, &[Some("self".into())], Syntax::Rust);
        source
            .iter()
            .zip(bindings)
            .map(|((token, _), binding)| match binding {
                Binding::Type(slot) => Part::Type(slot),
                Binding::Value(0) => Part::Receiver,
                Binding::Local if matches!(token, Token::Ident(word) if word == "owns") => {
                    Part::Owns
                }
                _ => Part::Fixed(token.clone()),
            })
            .collect()
    }

    fn instantiate(
        &self,
        arguments: &[Vec<Token>],
        value: &[Token],
        transfer: Option<&str>,
    ) -> Vec<Vec<Token>> {
        debug_assert_eq!(self.arity, arguments.len());
        self.clauses.iter().map(|clause| {
            let mut terms = Vec::new();
            if let Some(access) = transfer
                && !matches!(clause.first(), Some(Part::Owns))
                && !matches!(clause.first(), Some(Part::Fixed(Token::Ident(word))) if word == "if")
            {
                terms.push(ident(access));
            }
            for part in clause {
                match part {
                    Part::Type(slot) => terms.extend_from_slice(&arguments[*slot]),
                    Part::Receiver => terms.extend_from_slice(value),
                    Part::Owns => terms.push(ident(transfer.unwrap_or("owns"))),
                    Part::Fixed(token) => terms.push(token.clone()),
                }
            }
            terms
        }).collect()
    }

    fn abstract_owner(&self) -> bool {
        matches!(self.clauses.as_slice(), [clause]
            if matches!(clause.as_slice(), [Part::Fixed(Token::Ident(word))] if word == "abstract"))
    }
}

/// The type resources the Rust core library declares, by type name.
fn type_resources() -> &'static BTreeMap<String, TypeResource> {
    static DECLARED: std::sync::OnceLock<BTreeMap<String, TypeResource>> =
        std::sync::OnceLock::new();
    DECLARED.get_or_init(|| {
        declared_type_resources(crate::languages::rust::standard_library::type_resource_library())
    })
}

/// The clauses of the type resource the library declares for `name` at
/// `arguments`, of the value `value`: each `self` is `value` and each type
/// parameter its argument. Each clause keeps its `owns` or `views`.
pub(super) fn type_resource_clauses(
    name: &str,
    arguments: &[Vec<Token>],
    value: &[Token],
) -> Option<Vec<Vec<Token>>> {
    let resource = type_resources().get(name)?;
    (arguments.len() == resource.arity).then(|| resource.instantiate(arguments, value, None))
}

/// A Rust type as a signature writes it, `Box<Box<u32>>`: its path and its
/// type arguments. A value's type keeps the type its declaration gives it,
/// so `==` on the value can follow what the type owns
/// (`design/abstract-types.md`, "Values that own memory, and `==`").
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct DeclaredRustType {
    name: String,
    arguments: Vec<DeclaredRustType>,
}

impl DeclaredRustType {
    /// The type `tokens` spell, a path with optional type arguments; `None`
    /// for a reference, pointer, slice, tuple or `fn` type. A `>>` closes two
    /// argument lists, and the end of `tokens` closes any left open.
    pub(super) fn of_tokens(tokens: &[Token]) -> Option<Self> {
        let mut pending_closes = 0usize;
        let mut at = 0usize;
        let parsed = Self::parse(tokens, &mut at, &mut pending_closes)?;
        (at == tokens.len()).then_some(parsed)
    }

    fn parse(tokens: &[Token], at: &mut usize, pending_closes: &mut usize) -> Option<Self> {
        let mut name = String::new();
        loop {
            let Some(Token::Ident(segment)) = tokens.get(*at) else {
                return None;
            };
            name.push_str(segment);
            *at += 1;
            if tokens.get(*at) != Some(&Token::ColonColon) {
                break;
            }
            name.push_str("::");
            *at += 1;
        }
        let mut arguments = Vec::new();
        if tokens.get(*at) == Some(&Token::LessThan) {
            *at += 1;
            loop {
                arguments.push(Self::parse(tokens, at, pending_closes)?);
                if *pending_closes > 0 {
                    *pending_closes -= 1;
                    break;
                }
                match tokens.get(*at) {
                    Some(Token::Comma) => *at += 1,
                    Some(Token::GreaterThan) => {
                        *at += 1;
                        break;
                    }
                    Some(Token::ShiftRight) => {
                        *at += 1;
                        *pending_closes += 1;
                        break;
                    }
                    None => break,
                    Some(_) => return None,
                }
            }
        }
        Some(Self { name, arguments })
    }

    /// The type retained by a record field after substituting the
    /// containing record's parameters.
    pub(super) fn of_instance(name: &str) -> Self {
        let (name, arguments) = crate::languages::rust::names::type_parts::<&str>(name);
        Self {
            name: name.to_string(),
            arguments: arguments.into_iter().map(Self::of_instance).collect(),
        }
    }

    /// Recover the canonical importer spelling of an owned cell.
    pub(super) fn instance_name(&self) -> String {
        let mut name = self.name.clone();
        for argument in &self.arguments {
            crate::languages::rust::names::push_type_argument(&mut name, &argument.instance_name());
        }
        name
    }

    /// The cell a value of this type owns through itself, when its type
    /// declaration says `owns *self`: `Some(Some(t))` where a clause
    /// `owns X(*self)` gives the cell the type `X`, here `t`, and
    /// `Some(None)` where nothing types it. `None` where the type owns no
    /// such cell, or declares nothing.
    pub(in crate::surface) fn owned_cell(&self) -> Option<Option<Self>> {
        let resource = type_resources().get(&self.name)?;
        use Part::*;
        if resource.arity != self.arguments.len()
            || !resource
                .clauses
                .iter()
                .any(|clause| matches!(clause.as_slice(), [Owns, Fixed(Token::Star), Receiver]))
        {
            return None;
        }
        let typed = resource.clauses.iter().find_map(|clause| {
            let [
                Owns,
                ty,
                Fixed(Token::LParen),
                Fixed(Token::Star),
                Receiver,
                Fixed(Token::RParen),
            ] = clause.as_slice()
            else {
                return None;
            };
            match ty {
                Type(slot) => self.arguments.get(*slot).cloned(),
                Fixed(Token::Ident(name)) => Some(Self {
                    name: name.clone(),
                    arguments: Vec::new(),
                }),
                _ => None,
            }
        });
        Some(typed)
    }
}

impl DeclaredRustType {
    /// Whether `==` on values of this type compares a cell each owns
    /// through itself, not only their direct parts.
    pub(in crate::surface) fn owns_its_cell(&self) -> bool {
        self.owned_cell().is_some()
    }

    /// The Rust spelling of a value of this type's direct part, which a
    /// cast to it names alone: a box's is its address, `*mut u32` for
    /// `Box<u32>` and `*mut T` for `Box<T>`. A type parameter keeps this
    /// spelling at each instance, `*mut Box<u32>` at `T = Box<u32>`.
    pub(in crate::surface) fn direct_part_spelling(&self) -> Option<String> {
        Some(format!("*mut {}", self.owned_cell()??))
    }
}

impl std::fmt::Display for DeclaredRustType {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.name)?;
        if !self.arguments.is_empty() {
            formatter.write_str("<")?;
            for (index, argument) in self.arguments.iter().enumerate() {
                if index > 0 {
                    formatter.write_str(", ")?;
                }
                write!(formatter, "{argument}")?;
            }
            formatter.write_str(">")?;
        }
        Ok(())
    }
}

/// The declared Rust type of the value `term` names, given the types a
/// function's signature declares (`values`): a parameter or `result` by its
/// signature, `*e` by the cell `e`'s type owns through itself, and `old(e)`
/// or `at(p, e)` as `e`. A cast, a field or a call result has none.
pub(in crate::surface) fn declared_type_of(
    term: &SyntaxTerm,
    values: &BTreeMap<String, DeclaredRustType>,
) -> Option<DeclaredRustType> {
    let program = |expression: &ProgramExpression| -> Option<DeclaredRustType> {
        let mut loads = 0usize;
        let mut expression = expression;
        while let ProgramExpression::Load(inner) = expression {
            loads += 1;
            expression = inner;
        }
        let ProgramExpression::Variable(crate::kernel::BindingName::Named(name)) = expression
        else {
            return None;
        };
        let mut declared = values.get(name.as_str())?.clone();
        for _ in 0..loads {
            declared = declared.owned_cell()??;
        }
        Some(declared)
    };
    match term {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            values.get(name.as_str()).cloned()
        }
        SyntaxTerm::ProgramExpression(expression) => program(expression),
        SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::Load,
        } => declared_type_of(operand, values)?.owned_cell()?,
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => declared_type_of(inner, values),
        _ => None,
    }
}

/// Whether `term` is, or reads through, a parameter by name rather than
/// `result`: its value is the one the parameter held at entry.
pub(in crate::surface) fn names_parameter(term: &SyntaxTerm) -> bool {
    parameter_name(term).is_some()
}

pub(super) fn parameter_name(term: &SyntaxTerm) -> Option<&str> {
    let mut expression = match term {
        SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
            return (name != "result").then_some(name.as_str());
        }
        SyntaxTerm::ProgramExpression(expression) => expression,
        SyntaxTerm::CUnary { operand, .. } | SyntaxTerm::Field { base: operand, .. } => {
            return parameter_name(operand);
        }
        _ => return None,
    };
    while let ProgramExpression::Load(inner) = expression {
        expression = inner;
    }
    match expression {
        ProgramExpression::Variable(crate::kernel::BindingName::Named(name))
            if name != "result" =>
        {
            Some(name.as_str())
        }
        _ => None,
    }
}

/// The type both sides of `left == right` declare, where it owns a cell
/// through itself: `==` then compares that cell's value too.
pub(in crate::surface) fn declared_owning_comparison(
    left: &SyntaxTerm,
    right: &SyntaxTerm,
    values: &BTreeMap<String, DeclaredRustType>,
) -> Option<DeclaredRustType> {
    let declared = declared_type_of(left, values)?;
    (declared_type_of(right, values).as_ref() == Some(&declared) && declared.owns_its_cell())
        .then_some(declared)
}

/// A declaration with just `abstract;` seals the resource of a whole
/// imported value. It has no client-visible fields or pointer representation.
pub(super) fn abstract_type_resource(name: &str) -> bool {
    type_resources()
        .get(name)
        .is_some_and(TypeResource::abstract_owner)
}

/// Whether the library declares a type resource for the type `name`.
pub(super) fn declares_type_resource(name: &str) -> bool {
    type_resources().contains_key(name)
}

/// The `type NAME<P, ...> { clause; ... }` declarations in `source`.
fn declared_type_resources(source: &str) -> BTreeMap<String, TypeResource> {
    let (tokens, positions) = tokenizer::tokenize(source, None).expect("the library tokenizes");
    let source = tokens.iter().cloned().zip(positions).collect::<Vec<_>>();
    let mut declared = BTreeMap::new();
    let mut at = 0;
    while at < tokens.len() {
        let (Some(Token::Ident(keyword)), Some(Token::Ident(name)), Some(Token::LessThan)) =
            (tokens.get(at), tokens.get(at + 1), tokens.get(at + 2))
        else {
            at += 1;
            continue;
        };
        if keyword != "type" {
            at += 1;
            continue;
        }
        let mut parameters = Vec::new();
        let mut cursor = at + 3;
        while let Some(Token::Ident(parameter)) = tokens.get(cursor) {
            parameters.push(parameter.clone());
            cursor += 1;
            if tokens.get(cursor) == Some(&Token::Comma) {
                cursor += 1;
            }
        }
        if tokens.get(cursor) != Some(&Token::GreaterThan)
            || tokens.get(cursor + 1) != Some(&Token::LBrace)
        {
            at += 1;
            continue;
        }
        cursor += 2;
        let mut clauses = Vec::new();
        let mut start = cursor;
        let mut depth = 0usize;
        while let Some(token) = tokens.get(cursor) {
            cursor += 1;
            let end = match token {
                Token::RBrace if depth == 0 => break,
                Token::Semicolon if depth == 0 => cursor - 1,
                Token::LParen | Token::LBracket | Token::LBrace => {
                    depth += 1;
                    continue;
                }
                Token::RParen | Token::RBracket | Token::RBrace => {
                    depth -= 1;
                    if depth != 0 || *token != Token::RBrace {
                        continue;
                    }
                    cursor
                }
                _ => continue,
            };
            clauses.push(TypeResource::clause(&parameters, &source[start..end]));
            start = cursor;
        }
        let owner = TypeResource {
            arity: parameters.len(),
            clauses,
        };
        assert!(
            declared.insert(name.clone(), owner).is_none(),
            "duplicate library owner {name}"
        );
        at = cursor;
    }
    declared
}

pub(super) fn derive_reference_authority(
    source: &[Spanned],
    written: &BTreeSet<usize>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    enum_types: &BTreeMap<String, crate::kernel::TypeParameterName>,
    ownership: &Ownership<'_>,
) -> Result<(Vec<Spanned>, BTreeSet<usize>), ClickError> {
    let mut output = Vec::with_capacity(source.len());
    // The written instances' `fn` tokens, at their indices in the output:
    // derived clauses shift every later token.
    let mut moved = BTreeSet::new();
    let copy = |output: &mut Vec<Spanned>, moved: &mut BTreeSet<usize>, at: usize| {
        if written.contains(&at) {
            moved.insert(output.len());
        }
        output.push(source[at].clone());
    };
    let mut index = 0;
    // Keep the receiver type until the end of its implementation.
    let mut receiver: Option<(&[Spanned], usize, bool)> = None;
    // Where each `extern fn` the sidecar writes is declared.
    let mut trusted = BTreeSet::new();
    while index < source.len() {
        if receiver
            .as_ref()
            .is_some_and(|(_, close, _)| index > *close)
        {
            receiver = None;
        }
        if let Some(implementation) = super::rust_type_resources::impl_receiver(source, index) {
            let open = implementation.path.end;
            let path = &source[implementation.path.clone()];
            if struct_layouts.contains_key(&implementation.name)
                && let Some(parameter) = implementation.consuming_receiver(source)
            {
                // Compiler glue runs on the initialized place of the moved
                // record. Combine the authority of the place with the same
                // type resource that an ordinary move transfers.
                let position = &source[parameter.start].1;
                if !ownership.transfers_fields(&implementation.name) {
                    return Err(error_at(
                        position,
                        "a consuming receiver needs its record's field resources",
                    ));
                }
                for at in index..parameter.start {
                    copy(&mut output, &mut moved, at);
                }
                output.extend(at(position, vec![Token::Amp, ident("mut")]));
                index = parameter.end;
                for at in parameter {
                    copy(&mut output, &mut moved, at);
                }
                for grant in [
                    Grant::Reference {
                        mutable: true,
                        referent: Referent::Value,
                    },
                    Grant::Owned {
                        owner: path.iter().map(|(token, _)| token.clone()).collect(),
                    },
                ] {
                    output.extend(clause_for(&ReferenceParameter {
                        name: "self".into(),
                        grant,
                        position: position.clone(),
                    }));
                }
                output.push((Token::RustReceiverEnd, position.clone()));
                continue;
            }
            if (implementation.destructor.is_none()
                || enum_types.contains_key(&implementation.name))
                && let Some(close) = matching(source, open)
            {
                receiver = Some((path, close, written.contains(&index)));
                for at in index..=open {
                    copy(&mut output, &mut moved, at);
                }
                index = open + 1;
                continue;
            }
        }
        // The trait-object rule supplies authority in trait blocks and
        // their implementations. Address-taking destructors state their own.
        if (is_ident(source.get(index), "trait") || is_ident(source.get(index), "impl"))
            && let Some(open) = (index..source.len())
                .find(|&at| matches!(source[at].0, Token::LBrace | Token::Semicolon))
                .filter(|&at| source[at].0 == Token::LBrace)
            && let Some(close) = matching(source, open)
        {
            for at in index..=close {
                copy(&mut output, &mut moved, at);
            }
            index = close + 1;
            continue;
        }
        let declared_elsewhere = index > 0
            && (is_ident(source.get(index - 1), "extern")
                || is_ident(source.get(index - 1), "contract"));
        // Written crate instances are checked at the generic declaration.
        // Their substituted signatures grant the same authority to callers.
        let instance = written.contains(&index);
        let specialized = instance || receiver.is_some_and(|(_, _, generated)| generated);
        // An `extern` contract is trusted, also at each instance's types. An
        // instance follows its declaration and keeps the position of its
        // `fn`, which tells a trusted one from a verified one.
        let mut external = index > 0 && is_ident(source.get(index - 1), "extern");
        if external && specialized {
            external = trusted.contains(&source[index].1);
        } else if external && is_ident(source.get(index), "fn") {
            trusted.insert(&source[index].1);
        }
        let start = output.len();
        if is_ident(source.get(index), "fn")
            && (!declared_elsewhere || specialized || external)
            && let Some(next) = rewrite_function(
                source,
                index,
                instance,
                Types {
                    ownership,
                    instance: specialized,
                    external,
                    structs: struct_layouts,
                    enums: enum_types,
                    receiver: receiver.map(|(path, _, _)| path),
                },
                &mut output,
            )?
        {
            if instance {
                moved.insert(start);
            }
            index = next;
            continue;
        }
        copy(&mut output, &mut moved, index);
        index += 1;
    }
    Ok((output, moved))
}

/// Writes the `fn` item at `index` with the clauses its reference
/// parameters' types grant, returning the index after its clause block; or
/// `None`, with nothing written, for an item the rule does not cover. An
/// `extern` contract is only checked, and stays as written.
fn rewrite_function(
    source: &[Spanned],
    index: usize,
    instance: bool,
    types: Types<'_>,
    output: &mut Vec<Spanned>,
) -> Result<Option<usize>, ClickError> {
    // The name, a plain path, then a generic function's type parameters or
    // a written instance's type arguments, `<T>`.
    let mut after_name = index + 1;
    if !matches!(source.get(after_name), Some((Token::Ident(_), _))) {
        return Ok(None);
    }
    after_name += 1;
    while source.get(after_name).map(|(token, _)| token) == Some(&Token::ColonColon) {
        if !matches!(source.get(after_name + 1), Some((Token::Ident(_), _))) {
            return Ok(None);
        }
        after_name += 2;
    }
    if instance {
        // Library instances have their own explicit interface. In particular
        // a slot operation may transfer the value without opening its payload.
        if super::rust_type_resources::signature_type(&source[index + 1..after_name])
            .is_some_and(|name| crate::languages::rust::standard_library::is_library_generic(&name))
        {
            return Ok(None);
        }
    }
    if source.get(after_name).map(|(token, _)| token) == Some(&Token::LessThan) {
        let Some(close) = matching(source, after_name) else {
            return Ok(None);
        };
        after_name = close + 1;
    }
    if source.get(after_name).map(|(token, _)| token) != Some(&Token::LParen) {
        return Ok(None);
    }
    let Some(list_close) = matching(source, after_name) else {
        return Ok(None);
    };
    let Some(body_open) = (list_close..source.len())
        .find(|&at| matches!(source[at].0, Token::LBrace | Token::Semicolon))
        .filter(|&at| source[at].0 == Token::LBrace)
    else {
        return Ok(None);
    };
    let body_close = matching(source, body_open)
        .ok_or_else(|| error_at(&source[body_open].1, "unterminated `fn` contract"))?;
    let mut parameters = reference_parameters(&source[after_name + 1..list_close], types);
    // The result transfers its owner in the opposite direction.
    let result_type = source[(list_close + 2).min(body_open)..body_open]
        .iter()
        .take_while(|(token, _)| !matches!(token, Token::Ident(word) if word == "diverges"))
        .cloned()
        .collect::<Vec<_>>();
    if source.get(list_close + 1).map(|(token, _)| token) == Some(&Token::Arrow)
        && let Some(grant) = owned_value(&result_type, types)
    {
        parameters.push(ReferenceParameter {
            name: "result".into(),
            grant,
            position: source[list_close + 1].1.clone(),
        });
    }
    if parameters.is_empty() {
        return Ok(None);
    }
    let clauses = split_clauses(&source[body_open + 1..body_close]);
    let stated = StatedAuthority::read(&clauses);
    if types.external {
        for parameter in &parameters {
            let clauses = parameter.unstated_move(&stated);
            if !clauses.is_empty() && types.instance {
                return Err(error_at(
                    &parameter.position,
                    format!(
                        "this generic `extern fn` takes `{name}` by value, and a call \
                         passes a struct whose destructor has its own contract; no clause \
                         for `{name}` here can state that the call takes `{clauses}`, so \
                         Click refuses the call",
                        name = parameter.name,
                        clauses = source_text(&clauses),
                    ),
                ));
            }
            if !clauses.is_empty() {
                return Err(error_at(
                    &parameter.position,
                    format!(
                        "this `extern fn` takes `{name}` by value, but its contract does not \
                         say that the caller gives up all that `{name}` owns; write a \
                         `consumes` clause for it, outside any `if`, such as `{clauses}`",
                        name = parameter.name,
                        clauses = source_text(&clauses),
                    ),
                ));
            }
        }
        if !types.instance {
            return Ok(None);
        }
    }
    let mut derived = Vec::new();
    for parameter in &parameters {
        if let Grant::Reference { mutable: false, .. } = parameter.grant
            && let Some(position) = stated.owns_through(&parameter.name)
        {
            return Err(error_at(
                position,
                format!(
                    "`{name}` is a shared reference, which grants `views` of what it \
                     refers to, not `owns`; take `&mut` or write `views`",
                    name = parameter.name
                ),
            ));
        }
        if !stated.contains(&parameter.name) {
            derived.extend(clause_for(parameter));
        }
    }
    output.extend(source[index..=body_open].iter().cloned());
    output.extend(derived);
    output.extend(source[body_open + 1..=body_close].iter().cloned());
    Ok(Some(body_close + 1))
}

/// The struct, enum and receiver types a sidecar's parameters may name.
#[derive(Clone, Copy)]
struct Types<'a> {
    ownership: &'a Ownership<'a>,
    instance: bool,
    /// An `extern` contract as the sidecar writes it.
    external: bool,
    structs: &'a BTreeMap<String, RecordLayout>,
    enums: &'a BTreeMap<String, crate::kernel::TypeParameterName>,
    /// The type of a receiver in an inherent, Drop or Destruct implementation.
    receiver: Option<&'a [Spanned]>,
}

/// The parameters, in a `fn` head's list, whose type grants authority.
fn reference_parameters(list: &[Spanned], types: Types<'_>) -> Vec<ReferenceParameter> {
    let mut parameters = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (at, (token, _)) in list.iter().enumerate() {
        match token {
            Token::LParen | Token::LBracket | Token::LessThan => depth += 1,
            Token::RParen | Token::RBracket | Token::GreaterThan => depth -= 1,
            Token::ShiftRight => depth -= 2,
            Token::Comma if depth == 0 => {
                parameters.extend(reference_parameter(&list[start..at], types));
                start = at + 1;
            }
            _ => {}
        }
    }
    parameters.extend(reference_parameter(&list[start..], types));
    parameters
}

/// `name: &'a mut T`, `&self`, `&mut self` or `name: Box<R>` for a type the
/// rule covers.
fn reference_parameter(tokens: &[Spanned], types: Types<'_>) -> Option<ReferenceParameter> {
    // A consuming destructor receives the entire value, including the
    // resource of the selected variant.
    if let [(Token::Ident(name), position)] = tokens
        && name == "self"
        && let Some(receiver) = types.receiver
        && imported_value(receiver, types)
    {
        return Some(ReferenceParameter {
            name: name.clone(),
            grant: Grant::Owned {
                owner: receiver.iter().map(|(t, _)| t.clone()).collect(),
            },
            position: position.clone(),
        });
    }
    // A receiver, `&'a mut self`, refers to a value of the block's type.
    if let Some((self_token, prefix)) = tokens.split_last()
        && matches!(&self_token.0, Token::Ident(word) if word == "self")
        && let [(Token::Amp, position), rest @ ..] = prefix
    {
        let rest = match rest {
            [(Token::Lifetime(_), _), rest @ ..] => rest,
            rest => rest,
        };
        let mutable = match rest {
            [] => false,
            [(Token::Ident(word), _)] if word == "mut" => true,
            _ => return None,
        };
        let receiver = types.receiver?;
        let tokens = receiver
            .iter()
            .map(|(token, _)| token.clone())
            .collect::<Vec<_>>();
        let referent = if imported_value(receiver, types) {
            Referent::Enum(tokens)
        } else {
            record_referent(receiver, types)?
        };
        return Some(ReferenceParameter {
            name: "self".into(),
            grant: Grant::Reference { mutable, referent },
            position: position.clone(),
        });
    }
    let tokens = if is_ident(tokens.first(), "mut") {
        &tokens[1..]
    } else {
        tokens
    };
    let [(Token::Ident(name), position), (Token::Colon, _), rest @ ..] = tokens else {
        return None;
    };
    if name == "self" && !types.external {
        return None;
    }
    let grant = types
        .external
        .then(|| owning_struct(rest, types))
        .flatten()
        .or_else(|| owned_value(rest, types));
    if let Some(grant) = grant {
        return Some(ReferenceParameter {
            name: name.clone(),
            grant,
            position: position.clone(),
        });
    }
    if name == "self" {
        return None;
    }
    let [(Token::Amp, _), rest @ ..] = rest else {
        return None;
    };
    let rest = match rest {
        [(Token::Lifetime(_), _), rest @ ..] => rest,
        rest => rest,
    };
    let (mutable, rest) = match rest {
        [(Token::Ident(word), _), rest @ ..] if word == "mut" => (true, rest),
        rest => (false, rest),
    };
    let referent = match rest {
        [(Token::Ident(scalar), _)] if rust_syntax::rust_scalar_type(scalar).is_some() => {
            Referent::Value
        }
        [
            (Token::LBracket, _),
            (Token::Ident(scalar), _),
            (Token::RBracket, _),
        ] if rust_syntax::rust_scalar_type(scalar).is_some() => Referent::Slice,
        [
            (Token::LBracket, _),
            (Token::Ident(scalar), _),
            (Token::Semicolon, _),
            length @ ..,
            (Token::RBracket, _),
        ] if rust_syntax::rust_scalar_type(scalar).is_some() && !length.is_empty() => {
            Referent::Array(length.iter().map(|(token, _)| token.clone()).collect())
        }
        ty if imported_value(ty, types) => {
            Referent::Enum(ty.iter().map(|(token, _)| token.clone()).collect())
        }
        // An option of a scalar is one value of the library's `Option<T>`.
        [
            (Token::Ident(option), _),
            (Token::LessThan, _),
            (Token::Ident(scalar), _),
            (Token::GreaterThan, _),
        ] if option == "Option" && rust_syntax::rust_scalar_type(scalar).is_some() => {
            Referent::Value
        }
        path => record_referent(path, types)?,
    };
    Some(ReferenceParameter {
        name: name.clone(),
        grant: Grant::Reference { mutable, referent },
        position: position.clone(),
    })
}

/// A crate enum, or a struct of scalar fields, at `path`: `*x` names all of
/// a value of it.
fn record_referent(path: &[Spanned], types: Types<'_>) -> Option<Referent> {
    let name = super::rust_type_resources::signature_type(path)?;
    if types.enums.contains_key(&name) {
        return Some(Referent::Value);
    }
    scalar_record(types.structs.get(&name)?, types.structs).then_some(Referent::Value)
}

/// A direct concrete transfer exposes the individual cells of a
/// declared resource only when every argument is a scalar record.
/// Inspect the resolved arguments, including their full crate paths.
fn declared_cells(instance: &str, types: Types<'_>) -> Option<Grant> {
    let (name, arguments) = super::rust_type_resources::split_type(instance);
    let resource = type_resources().get(&name)?;
    if resource.abstract_owner()
        || arguments.len() != resource.arity
        || !arguments.iter().all(|argument| {
            types
                .structs
                .get(argument)
                .is_some_and(|layout| scalar_record(layout, types.structs))
        })
    {
        return None;
    }
    let arguments = arguments
        .iter()
        .map(|arg| ContractType::rust(arg).tokens())
        .collect::<Result<_, _>>()
        .expect("resolved record paths");
    Some(Grant::Typed {
        resource,
        arguments,
    })
}

fn imported_value(tokens: &[Spanned], types: Types<'_>) -> bool {
    super::rust_type_resources::signature_type(tokens)
        .and_then(|name| types.enums.get(&name))
        // A borrowed handle is a primitive value too. Its backing loan
        // supplies the authority, and the handle has no owner of its own.
        .is_some_and(|ty| {
            ty.is_enum()
                || ty
                    .primitive_instance()
                    .is_some_and(|app| declares_type_resource(app.name()))
        })
}

/// A move has no independent rules about paths, capitalization or
/// particular constructors. Keep a generic instance folded. A direct
/// concrete signature that exposes a scalar record still grants its
/// declared cells individually, as required for ordinary field access.
fn owned_value(tokens: &[Spanned], types: Types<'_>) -> Option<Grant> {
    let name = super::rust_type_resources::signature_type(tokens)?;
    let transfer = types.ownership.transfer(&name)?;
    if !types.instance
        && let super::rust_type_resources::Transfer::Declared(instance) = transfer
        && let Some(grant) = declared_cells(&instance, types)
    {
        return Some(grant);
    }
    Some(Grant::Owned {
        owner: tokens.iter().map(|(token, _)| token.clone()).collect(),
    })
}

/// A crate struct with fields that own something, at `tokens`.
fn owning_struct(tokens: &[Spanned], types: Types<'_>) -> Option<Grant> {
    let name = super::rust_type_resources::signature_type(tokens)?;
    let fields = types
        .ownership
        .owning_fields(&name)?
        .into_iter()
        .map(|(field, ty)| Some((field, ContractType::rust(&ty).tokens().ok()?)))
        .collect::<Option<Vec<_>>>()?;
    (!fields.is_empty()).then(|| Grant::Fields {
        owner: tokens.iter().map(|(token, _)| token.clone()).collect(),
        folded: types.ownership.transfer(&name).is_some(),
        fields,
    })
}

/// A struct whose every field is one scalar value or an embedded struct of
/// them: `*x` names all of it.
fn scalar_record(layout: &RecordLayout, structs: &BTreeMap<String, RecordLayout>) -> bool {
    !layout.fields().is_empty()
        && layout.fields().values().all(|field| {
            !field.interface_type().is_thin_pointer()
                && field.enum_name().is_none()
                && field.union_name().is_none()
                && field.function_pointer_signature().is_none()
                && field.array_element_width().is_none()
                && field.array_shape().is_none()
                && field.struct_name().is_none_or(|name| {
                    structs
                        .get(name)
                        .is_some_and(|inner| scalar_record(inner, structs))
                })
        })
}

/// An explicit resource clause replaces the default for each value
/// it names. Index a signature once, including the location of any
/// exclusive access through that value. Returned loans use the same rule.
#[derive(Default)]
pub(super) struct StatedAuthority<'a> {
    mentions: BTreeSet<&'a str>,
    /// Where a `consumes` clause takes a name or a field of it as an argument
    /// of its resource: the clause and the name's index in it. A name read
    /// in a condition, a bound or a larger expression is not taken.
    taken: BTreeMap<&'a str, Vec<(&'a [Spanned], usize)>>,
    exclusive: BTreeMap<&'a str, &'a SourcePosition>,
}

impl<'a> StatedAuthority<'a> {
    pub(super) fn read(clauses: &'a [Vec<Spanned>]) -> Self {
        let mut out = Self::default();
        for clause in clauses {
            crate::instrumentation::record_deterministic_work(clause.len());
            if !clause.iter().any(|(token, _)| matches!(token, Token::Ident(word)
                if matches!(word.as_str(), "owns" | "views" | "consumes" | "produces" | "projects" | "moves_in" | "moves_out" | "allocates")))
            {
                continue;
            }
            let types = super::contract_bindings::rust_type_positions(clause);
            let consumes = is_ident(clause.first(), "consumes")
                && matches!(clause.get(1), Some((Token::Ident(_), _)));
            let mut depth = 0usize;
            for (at, (token, position)) in clause.iter().enumerate() {
                match token {
                    Token::LParen | Token::LBracket | Token::LBrace => depth += 1,
                    Token::RParen | Token::RBracket | Token::RBrace => {
                        depth = depth.saturating_sub(1);
                    }
                    _ => {}
                }
                let Token::Ident(word) = token else { continue };
                if word == "owns" {
                    let place = match clause.get(at + 1..at + 3) {
                        Some([(Token::Star, _), (Token::Ident(name), _)])
                        | Some([(Token::Ident(name), _), (Token::Dot | Token::LBracket, _)]) => {
                            Some(name)
                        }
                        _ => None,
                    };
                    if let Some(name) = place {
                        out.exclusive.entry(name).or_insert(position);
                    }
                }
                // A qualified name, field, type argument or inferred entry
                // observation grants no authority over a namesake parameter.
                if at > 0
                    && !matches!(
                        clause[at - 1].0,
                        Token::Dot | Token::Arrow | Token::ColonColon
                    )
                    && !matches!(
                        clause.get(at + 1),
                        Some((Token::ColonColon | Token::LessThan, _))
                    )
                    && !types[at]
                {
                    out.mentions.insert(word);
                    if consumes
                        && depth == 1
                        && matches!(clause[at - 1].0, Token::LParen | Token::Comma)
                        && matches!(
                            clause.get(at + 1),
                            Some((Token::RParen | Token::Comma | Token::Dot, _))
                        )
                    {
                        out.taken.entry(word).or_default().push((clause, at));
                    }
                }
            }
        }
        out
    }

    pub(super) fn contains(&self, name: &str) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        self.mentions.contains(name)
    }

    fn takes(&self, name: &str) -> &[(&'a [Spanned], usize)] {
        let uses = self.taken.get(name).map_or(&[][..], Vec::as_slice);
        crate::instrumentation::record_deterministic_work(1 + uses.len());
        uses
    }

    fn owns_through(&self, name: &str) -> Option<&SourcePosition> {
        self.exclusive.get(name).copied()
    }
}

/// The clauses the parameter's type grants: `owns *x;`, `views
/// x[0..x.len()];`, or a box's `consumes allocation(b, sizeof(R)); consumes
/// *b;` (`produces` for the result).
fn clause_for(parameter: &ReferenceParameter) -> Vec<Spanned> {
    let name = || ident(&parameter.name);
    let mut tokens = Vec::new();
    match &parameter.grant {
        Grant::Typed {
            resource,
            arguments,
        } => {
            let access = if parameter.name == "result" {
                "produces"
            } else {
                "consumes"
            };
            for clause in resource.instantiate(arguments, &[name()], Some(access)) {
                tokens.extend(clause);
                if tokens.last() != Some(&Token::RBrace) {
                    tokens.push(Token::Semicolon);
                }
            }
            return at(&parameter.position, tokens);
        }
        Grant::Owned { owner } | Grant::Fields { owner, .. } => {
            tokens.push(ident(if parameter.name == "result" {
                "produces"
            } else {
                "consumes"
            }));
            tokens.extend(owner.iter().cloned());
            tokens.extend([Token::LParen, name(), Token::RParen]);
        }
        Grant::Reference { mutable, referent } => {
            tokens.push(ident(if *mutable { "owns" } else { "views" }));
            match referent {
                Referent::Value => tokens.extend([Token::Star, name()]),
                Referent::Enum(owner) => {
                    tokens.extend([Token::Star, name()]);
                    let accesses: &[_] = if *mutable {
                        &["consumes", "produces"]
                    } else {
                        &["views"]
                    };
                    for access in accesses {
                        tokens.extend([Token::Semicolon, ident(access)]);
                        tokens.extend(owner.iter().cloned());
                        tokens.extend([Token::LParen, Token::Star, name(), Token::RParen]);
                    }
                }
                Referent::Slice => tokens.extend([
                    name(),
                    Token::LBracket,
                    Token::Number(0),
                    Token::DotDot,
                    name(),
                    Token::Dot,
                    ident("len"),
                    Token::LParen,
                    Token::RParen,
                    Token::RBracket,
                ]),
                Referent::Array(length) => {
                    tokens.extend([
                        name(),
                        Token::LBracket,
                        Token::Number(0),
                        Token::DotDot,
                        Token::LParen,
                    ]);
                    tokens.extend(length.iter().cloned());
                    tokens.extend([Token::RParen, Token::RBracket]);
                }
            }
        }
    }
    tokens.push(Token::Semicolon);
    at(&parameter.position, tokens)
}

/// Clauses as a sidecar writes them, for a diagnostic.
fn source_text(clauses: &[Spanned]) -> String {
    let mut text = String::new();
    let mut previous: Option<&Token> = None;
    for (token, _) in clauses {
        let word = matches!(token, Token::Ident(_));
        if matches!(previous, Some(Token::Comma | Token::Semicolon))
            || matches!(previous, Some(Token::Ident(_))) && (word || *token == Token::Star)
        {
            text.push(' ');
        }
        match token {
            Token::Ident(word) => text.push_str(word),
            other => text.push_str(other.spelling()),
        }
        previous = Some(token);
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The sidecar `source` with its reference parameters' authority
    /// derived, as text, one token per word.
    fn derived(source: &str) -> Result<String, ClickError> {
        let cell = RecordLayout::from_explicit_fields(
            vec![(
                "value".into(),
                crate::languages::interface::InterfaceType::UInt32,
                0,
                4,
            )],
            4,
            4,
        )
        .unwrap();
        let path = |segments: &[&str]| crate::languages::rust::names::path_name(segments);
        let structs = BTreeMap::from([(path(&["m", "Cell"]), cell)]);
        let enums = BTreeMap::from([(
            path(&["m", "Shape"]),
            crate::kernel::TypeParameterName::intern(&path(&["m", "Shape"])),
        )]);
        let (tokens, positions) = tokenize(source, None)?;
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let instances = BTreeMap::new();
        let ownership = Ownership::new(&source, &structs, &instances, Default::default());
        let (tokens, _) =
            derive_reference_authority(&source, &BTreeSet::new(), &structs, &enums, &ownership)?;
        Ok(tokens
            .iter()
            .map(|(t, _)| t)
            .map(|token| match token {
                Token::Ident(word) => word.clone(),
                Token::Number(value) => value.to_string(),
                Token::Star => "*".into(),
                Token::Dot => ".".into(),
                Token::DotDot => "..".into(),
                Token::Semicolon => ";".into(),
                Token::LBrace => "{".into(),
                Token::RBrace => "}".into(),
                Token::LParen => "(".into(),
                Token::RParen => ")".into(),
                Token::LBracket => "[".into(),
                Token::RBracket => "]".into(),
                Token::Colon => ":".into(),
                Token::Comma => ",".into(),
                Token::Amp => "&".into(),
                Token::EqualEqual => "==".into(),
                Token::LessThan => "<".into(),
                Token::GreaterThan => ">".into(),
                Token::ColonColon => "::".into(),
                Token::Arrow => "->".into(),
                other => format!("{other:?}"),
            })
            .collect::<Vec<_>>()
            .join(" "))
    }

    #[test]
    fn a_reference_parameter_holds_its_referent() {
        assert_eq!(
            derived("fn f(x: &mut i32, y: &u8, n: i32) { ensures *x == n; }").unwrap(),
            "fn f ( x : & mut i32 , y : & u8 , n : i32 ) { owns * x ; views * y ; \
             ensures * x == n ; }"
        );
    }

    #[test]
    fn a_slice_parameter_holds_its_elements() {
        assert_eq!(
            derived("fn f(a: &'s mut [u32], b: &[u8]) { }").unwrap(),
            "fn f ( a : & Lifetime(\"s\") mut [ u32 ] , b : & [ u8 ] ) { owns a [ 0 .. a . len \
             ( ) ] ; views b [ 0 .. b . len ( ) ] ; }"
        );
    }

    #[test]
    fn an_array_parameter_holds_its_elements() {
        assert_eq!(
            derived("fn f(a: &mut [u32; 4], b: &[u8; 1 + 2]) { }").unwrap(),
            "fn f ( a : & mut [ u32 ; 4 ] , b : & [ u8 ; 1 Plus 2 ] ) { owns a \
             [ 0 .. ( 4 ) ] ; views b [ 0 .. ( 1 Plus 2 ) ] ; }"
        );
    }

    #[test]
    fn a_written_clause_states_its_parameter_s_authority() {
        // Narrower than the type: the callee promises not to write `x`.
        assert_eq!(
            derived("fn f(x: &mut i32, y: &mut i32) { views *x; }").unwrap(),
            "fn f ( x : & mut i32 , y : & mut i32 ) { owns * y ; views * x ; }"
        );
        let unchanged = "fn f ( b : & [ u8 ] ) { views b [ 0 .. 4 ] ; }";
        assert_eq!(derived(unchanged).unwrap(), unchanged);
    }

    #[test]
    fn an_enum_or_option_reference_holds_one_value() {
        assert_eq!(
            derived("fn f(o: &mut Option<u32>, s: &m::Shape) { }").unwrap(),
            "fn f ( o : & mut Option < u32 > , s : & m :: Shape ) { owns * o ; views * s ; }"
        );
    }

    #[test]
    fn an_inherent_method_receiver_holds_its_value() {
        assert_eq!(
            derived("impl m::Cell { fn get(&self) -> u32 { } fn set(&mut self, v: u32) { } }")
                .unwrap(),
            "impl m :: Cell { fn get ( & self ) -> u32 { views * self ; } fn set ( & mut self \
             , v : u32 ) { owns * self ; } }"
        );
        // Outside the block, `self` names nothing the rule knows.
        let unchanged = "impl m :: Cell { } fn f ( & self ) { }";
        assert_eq!(derived(unchanged).unwrap(), unchanged);
    }

    #[test]
    fn inherent_methods_transfer_arguments_from_both_binder_lists() {
        let signature =
            "impl < A > m :: Holder < A > { fn replace < B > ( & self , a : A , b : B ) -> A";
        let written = derived(&format!("{signature} {{ views * self ; }} }}")).unwrap();
        assert!(written.contains("consumes A ( a ) ;"), "{written}");
        assert!(written.contains("consumes B ( b ) ;"), "{written}");
        assert!(written.contains("produces A ( result ) ;"), "{written}");
        assert_eq!(written.matches("views * self").count(), 1, "{written}");

        let implementation =
            "impl < A > m :: Trait < A > for m :: Holder { fn call ( & self , a : A ) { } }";
        assert_eq!(derived(implementation).unwrap(), implementation);
    }

    #[test]
    fn defaults_resolve_declared_owners_and_bound_slots_in_the_signature() {
        assert_eq!(
            derived("fn f<item>(mut x: Box<item>, y: item) -> Vec<item> {}").unwrap(),
            "fn f < item > ( mut x : Box < item > , y : item ) -> Vec < item > { consumes Box < item > ( x ) ; consumes item ( y ) ; produces Vec < item > ( result ) ; }"
        );
        let source = "fn f ( x : Unknown ) { }";
        assert_eq!(derived(source).unwrap(), source);
        let source = "fn f < T > ( x : Box < T > ) { views Box < T > ( x ) ; }";
        assert_eq!(derived(source).unwrap(), source);
    }

    #[test]
    fn a_declared_resource_uses_slots_in_both_transfer_modes() {
        let library =
            declared_type_resources("type Pair<A, B> { owns A(self.B); owns B(self.A); }");
        let arguments = [vec![ident("B")], vec![ident("A")]];
        for access in [None, Some("consumes"), Some("produces")] {
            let clauses = library["Pair"].instantiate(&arguments, &[ident("x")], access);
            let expected = |part| {
                vec![
                    ident(access.unwrap_or("owns")),
                    ident(part),
                    Token::LParen,
                    ident("x"),
                    Token::Dot,
                    ident(part),
                    Token::RParen,
                ]
            };
            assert_eq!(clauses, [expected("B"), expected("A")]);
        }
    }

    #[test]
    fn a_box_moved_in_or_out_holds_its_allocation_and_record() {
        assert_eq!(
            derived("fn f(b: Box<m::Cell>) -> Box<m::Cell> { }").unwrap(),
            "fn f ( b : Box < m :: Cell > ) -> Box < m :: Cell > { consumes allocation ( b , \
             sizeof ( m :: Cell ) ) ; consumes * b ; consumes m :: Cell ( * b ) ; produces \
             allocation ( result , sizeof ( m :: Cell ) ) ; produces * result ; produces m :: \
             Cell ( * result ) ; }"
        );
        let written = "fn f ( b : Box < m :: Cell > ) { consumes * b ; }";
        assert_eq!(derived(written).unwrap(), written);
    }

    #[test]
    fn an_extern_contract_states_what_happens_to_each_owned_argument() {
        for (head, clause) in [
            ("fn f(b: Box<u64>)", "consumes Box<u64>(b);"),
            (
                "fn f(n: u32, v: Vec<Box<u64>>)",
                "consumes Vec<Box<u64>>(v);",
            ),
            ("fn f<T>(x: T) -> T", "consumes T(x);"),
            ("fn f<T>(mut x: Vec<T>)", "consumes Vec<T>(x);"),
            (
                "fn f(b: Box<m::Cell>)",
                "consumes allocation(b, sizeof(m::Cell)); consumes *b; consumes m::Cell(*b);",
            ),
        ] {
            let silent = format!("extern {head} {{ requires n == n; }}");
            let error = derived(&silent).unwrap_err().to_string();
            assert!(error.contains(&format!("such as `{clause}`")), "{error}");
            // The clause the message shows settles the parameter.
            derived(&format!("extern {head} {{ {clause} }}")).unwrap();
        }
        // Reading the value, lending it or giving it back does not take it,
        // nor does a clause that applies only sometimes.
        for clauses in [
            "views Box<u64>(b);",
            "owns Box<u64>(b);",
            "produces Box<u64>(b);",
            "ensures old(b) == old(b);",
            "if *b == 3u64 { views p[0..p.len()]; }",
            "if *b == 3u64 { consumes Box<u64>(b); }",
            "if *b == 3u64 { consumes Box<u64>(b); } else { consumes Box<u64>(b); }",
            "views p[0..*b];",
            "consumes pair(p, *b);",
            "consumes cells(p, f(b));",
        ] {
            let source = format!("extern fn f(b: Box<u64>, p: &[u32]) {{ {clauses} }}");
            let error = derived(&source).expect_err(clauses).to_string();
            assert!(error.contains("such as `consumes Box<u64>(b);`"), "{error}");
        }
        for clause in [
            "consumes pair(p, b);",
            "consumes allocation(b, 8);",
            "consumes Box<u64>(b); produces Box<u64>(result);",
        ] {
            derived(&format!(
                "extern fn f(b: Box<u64>, p: &[u32]) -> Box<u64> {{ {clause} }}"
            ))
            .expect(clause);
        }
        let method = "extern fn m::Cell::f(self: Box<u64>) { }";
        assert!(derived(method).unwrap_err().to_string().contains("`self`"));
        let second = "extern fn f(a: Box<u64>, b: Box<u64>) { consumes Box<u64>(a); }";
        let error = derived(second).unwrap_err().to_string();
        assert!(error.contains("takes `b` by value"), "{error}");
        // A `Copy` argument, a reference and a result move nothing in.
        for source in [
            "extern fn f ( n : u32 , c : m :: Cell ) { }",
            "extern fn f ( x : & Box < u64 > ) -> Box < u64 > { }",
        ] {
            assert_eq!(derived(source).unwrap(), source);
        }
    }

    #[test]
    fn owning_through_a_shared_reference_is_refused() {
        let error = derived("fn f(x: &i32) { owns *x; }").unwrap_err();
        assert!(error.to_string().contains("grants `views`"), "{error}");
        assert!(derived("fn f(b: &[u8]) { owns b[0..1]; }").is_err());
    }

    #[test]
    fn declarations_the_rule_does_not_cover_are_unchanged() {
        for source in [
            "extern fn f ( x : & mut i32 ) { }",
            "contract fn f ( x : & mut i32 ) { }",
            "fn f < T > ( x : & mut T ) { }",
            "fn f ( x : & mut Unknown ) { }",
            "fn f ( x : & mut & mut i32 ) { }",
            "trait S { fn f ( & mut self , x : & mut i32 ) ; }",
            "impl S for T { fn f ( & mut self , x : & mut i32 ) { } }",
        ] {
            assert_eq!(derived(source).unwrap(), source, "{source}");
        }
        assert_eq!(
            derived("impl S { fn f(&mut self, x: &mut i32) { } }").unwrap(),
            "impl S { fn f ( & mut self , x : & mut i32 ) { owns * x ; } }"
        );
    }
}
