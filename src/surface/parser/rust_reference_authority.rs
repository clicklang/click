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
//! `extern` and `contract` declarations keep their written clauses.

use super::rust_trait_objects::{Spanned, at, error_at, ident, is_ident, matching, split_clauses};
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
}

/// A type resource the library declares, `type Box<T> { owns
/// allocation(self, sizeof(T)); owns *self; }`: what holding a value of the
/// type holds, with `self` the value and the type parameters its arguments.
pub(super) struct TypeResource {
    parameters: Vec<String>,
    /// Each clause's tokens, from its `owns` or `views` to before its `;`.
    clauses: Vec<Vec<Token>>,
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
    if arguments.len() != resource.parameters.len() {
        return None;
    }
    Some(
        resource
            .clauses
            .iter()
            .map(|clause| {
                let mut tokens = Vec::new();
                for token in clause {
                    match token {
                        Token::Ident(word) if word == "self" => {
                            tokens.extend(value.iter().cloned())
                        }
                        Token::Ident(word) => match resource
                            .parameters
                            .iter()
                            .position(|parameter| parameter == word)
                        {
                            Some(index) => tokens.extend(arguments[index].iter().cloned()),
                            None => tokens.push(token.clone()),
                        },
                        _ => tokens.push(token.clone()),
                    }
                }
                tokens
            })
            .collect(),
    )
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
        let (name, arguments) = super::rust_type_resources::split_type(name);
        Self {
            name,
            arguments: arguments.iter().map(|ty| Self::of_instance(ty)).collect(),
        }
    }

    /// The type tokens `name` names in a type declaration's clause, with
    /// the declaration's parameters bound to this type's arguments.
    fn substituted(&self, parameters: &[String], name: &str) -> Option<Self> {
        match parameters.iter().position(|parameter| parameter == name) {
            Some(index) => self.arguments.get(index).cloned(),
            None => Some(Self {
                name: name.to_string(),
                arguments: Vec::new(),
            }),
        }
    }

    /// The cell a value of this type owns through itself, when its type
    /// declaration says `owns *self`: `Some(Some(t))` where a clause
    /// `owns X(*self)` gives the cell the type `X`, here `t`, and
    /// `Some(None)` where nothing types it. `None` where the type owns no
    /// such cell, or declares nothing.
    pub(in crate::surface) fn owned_cell(&self) -> Option<Option<Self>> {
        let resource = type_resources().get(&self.name)?;
        if resource.parameters.len() != self.arguments.len() {
            return None;
        }
        let owns = |clause: &[Token]| clause.first() == Some(&Token::Ident("owns".into()));
        let self_cell = [Token::Star, Token::Ident("self".into())];
        if !resource
            .clauses
            .iter()
            .any(|clause| owns(clause) && clause[1..] == self_cell)
        {
            return None;
        }
        let typed = resource.clauses.iter().find_map(|clause| {
            let [_, Token::Ident(type_name), Token::LParen, rest @ ..] = clause.as_slice() else {
                return None;
            };
            (owns(clause) && rest.len() == 3 && rest[..2] == self_cell && rest[2] == Token::RParen)
                .then(|| self.substituted(&resource.parameters, type_name))
                .flatten()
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
    type_resources().get(name).is_some_and(|resource| {
        matches!(resource.clauses.as_slice(), [clause]
            if matches!(clause.as_slice(), [Token::Ident(word)] if word == "abstract"))
    })
}

/// Whether the library declares a type resource for the type `name`.
pub(super) fn declares_type_resource(name: &str) -> bool {
    type_resources().contains_key(name)
}

/// The `type NAME<P, ...> { clause; ... }` declarations in `source`.
fn declared_type_resources(source: &str) -> BTreeMap<String, TypeResource> {
    let (tokens, _) = tokenizer::tokenize(source, None).expect("the library tokenizes");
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
        let mut clause = Vec::new();
        let mut depth = 0usize;
        while let Some(token) = tokens.get(cursor) {
            cursor += 1;
            match token {
                Token::RBrace if depth == 0 => break,
                Token::Semicolon if depth == 0 => clauses.push(std::mem::take(&mut clause)),
                Token::LParen | Token::LBracket | Token::LBrace => {
                    depth += 1;
                    clause.push(token.clone());
                }
                Token::RParen | Token::RBracket | Token::RBrace => {
                    depth -= 1;
                    clause.push(token.clone());
                    // A block clause, `if sizeof(T) != 0 { ... }`, ends at
                    // its brace.
                    if depth == 0 && *token == Token::RBrace {
                        clauses.push(std::mem::take(&mut clause));
                    }
                }
                _ => clause.push(token.clone()),
            }
        }
        declared.insert(
            name.clone(),
            TypeResource {
                parameters,
                clauses,
            },
        );
        at = cursor;
    }
    declared
}

pub(super) fn derive_reference_authority(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    written: BTreeSet<usize>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
    enum_types: &BTreeMap<String, crate::kernel::TypeParameterName>,
) -> Result<(Vec<Token>, Vec<SourcePosition>, BTreeSet<usize>), ClickError> {
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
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
    while index < source.len() {
        if receiver
            .as_ref()
            .is_some_and(|(_, close, _)| index > *close)
        {
            receiver = None;
        }
        if let Some(start) = receiver_start(&source, index)
            && let Some(open) = (start..source.len()).find(|&at| source[at].0 == Token::LBrace)
            && let Some(close) = matching(&source, open)
            && (start == index + 1
                || super::rust_type_resources::signature_type(&source[start..open])
                    .is_some_and(|name| enum_types.contains_key(&name)))
        {
            receiver = Some((&source[start..open], close, written.contains(&index)));
            for at in index..=open {
                copy(&mut output, &mut moved, at);
            }
            index = open + 1;
            continue;
        }
        // A trait block and a trait implementation hold their object by the
        // trait-object rule; a generic `impl` is written out at its instances.
        if (is_ident(source.get(index), "trait") || is_ident(source.get(index), "impl"))
            && !inherent_impl_at(&source, index)
            && let Some(open) = (index..source.len())
                .find(|&at| matches!(source[at].0, Token::LBrace | Token::Semicolon))
                .filter(|&at| source[at].0 == Token::LBrace)
            && let Some(close) = matching(&source, open)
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
        let start = output.len();
        if is_ident(source.get(index), "fn")
            && (!declared_elsewhere || instance || receiver.is_some_and(|(_, _, written)| written))
            && let Some(next) = rewrite_function(
                &source,
                index,
                instance,
                Types {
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
    // Leave receiver identifiers visible to parameter renaming, but
    // distinguish reads in inferred loan selectors until this pass.
    let (tokens, positions) = output
        .into_iter()
        .map(|(token, position)| match token {
            Token::RustLoanRead => (Token::Star, position),
            token => (token, position),
        })
        .unzip();
    Ok((tokens, positions, moved))
}

/// A Drop implementation borrows its enum in just the same way as a
/// function taking an explicit mutable reference to that enum.
fn receiver_start(source: &[Spanned], index: usize) -> Option<usize> {
    if inherent_impl_at(source, index) {
        return Some(index + 1);
    }
    if !is_ident(source.get(index), "impl") {
        return None;
    }
    let mut at = index + 1;
    if matches!(source.get(at), Some((Token::LessThan, _))) {
        at = matching(source, at)? + 1;
    }
    ((is_ident(source.get(at), "Drop") || is_ident(source.get(at), "Destruct"))
        && is_ident(source.get(at + 1), "for"))
    .then_some(at + 2)
}

/// `impl Type {`: an inherent `impl` block, which names no trait and no
/// type parameters.
pub(super) fn inherent_impl_at(source: &[Spanned], index: usize) -> bool {
    if !is_ident(source.get(index), "impl") {
        return false;
    }
    let mut at = index + 1;
    while let Some((token, _)) = source.get(at) {
        match token {
            Token::Ident(word) if word == "for" => return false,
            Token::Ident(_) | Token::ColonColon => at += 1,
            Token::LBrace => return true,
            _ => return false,
        }
    }
    false
}

/// Writes the `fn` item at `index` with the clauses its reference
/// parameters' types grant, returning the index after its clause block; or
/// `None`, with nothing written, for an item the rule does not cover.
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
        let path = source[index + 1..after_name]
            .iter()
            .map(|(token, _)| token.clone())
            .collect::<Vec<_>>();
        if path_type_name(&path)
            .is_some_and(|name| crate::languages::rust::standard_library::is_library_generic(&name))
        {
            return Ok(None);
        }
    }
    let mut callable_type_parameters = BTreeSet::new();
    if source.get(after_name).map(|(token, _)| token) == Some(&Token::LessThan) {
        let Some(close) = matching(source, after_name) else {
            return Ok(None);
        };
        collect_callable_type_parameters(
            &source[after_name + 1..close],
            &mut callable_type_parameters,
        );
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
    let mut parameters = reference_parameters(
        &source[after_name + 1..list_close],
        types,
        &callable_type_parameters,
    );
    // A box result, `-> Box<R>`, or a type parameter's, `-> T`, is produced
    // for the caller.
    let result_type = source[(list_close + 2).min(body_open)..body_open]
        .iter()
        .take_while(|(token, _)| !matches!(token, Token::Ident(word) if word == "diverges"))
        .cloned()
        .collect::<Vec<_>>();
    if source.get(list_close + 1).map(|(token, _)| token) == Some(&Token::Arrow)
        && let Some(grant) = typed_value(&result_type, types)
            .or_else(|| owned_value(&result_type, types, &callable_type_parameters))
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
    let mut derived = Vec::new();
    for parameter in &parameters {
        let mut written = false;
        for clause in &clauses {
            if !states_authority(clause, &parameter.name) {
                continue;
            }
            written = true;
            if let Grant::Reference { mutable: false, .. } = parameter.grant
                && let Some(position) = owned_place_of(clause, &parameter.name)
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
        }
        if !written {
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
    structs: &'a BTreeMap<String, RecordLayout>,
    enums: &'a BTreeMap<String, crate::kernel::TypeParameterName>,
    /// The type of a receiver in an inherent, Drop or Destruct implementation.
    receiver: Option<&'a [Spanned]>,
}

/// Collects type parameters bounded by `Fn`, `FnMut`, or `FnOnce` in a generic
/// parameter list: callable function pointers do not own an abstract value resource.
fn collect_callable_type_parameters(list: &[Spanned], out: &mut BTreeSet<String>) {
    let mut at = 0;
    while at < list.len() {
        let Token::Ident(name) = &list[at].0 else {
            at += 1;
            continue;
        };
        at += 1;
        let mut bounded_callable = false;
        if list.get(at).map(|(token, _)| token) == Some(&Token::Colon) {
            at += 1;
            let mut depth = 0usize;
            while at < list.len() && (depth > 0 || list[at].0 != Token::Comma) {
                match &list[at].0 {
                    Token::LParen | Token::LessThan | Token::LBracket | Token::LBrace => {
                        depth += 1;
                    }
                    Token::RParen | Token::GreaterThan | Token::RBracket | Token::RBrace => {
                        depth = depth.saturating_sub(1);
                    }
                    Token::Ident(bound)
                        if depth == 0 && matches!(bound.as_str(), "Fn" | "FnMut" | "FnOnce") =>
                    {
                        bounded_callable = true;
                    }
                    _ => {}
                }
                at += 1;
            }
        }
        if bounded_callable {
            out.insert(name.clone());
        }
        if list.get(at).map(|(token, _)| token) == Some(&Token::Comma) {
            at += 1;
        }
    }
}

/// The parameters, in a `fn` head's list, whose type grants authority.
fn reference_parameters(
    list: &[Spanned],
    types: Types<'_>,
    callable_type_parameters: &BTreeSet<String>,
) -> Vec<ReferenceParameter> {
    let mut parameters = Vec::new();
    let mut depth = 0i32;
    let mut start = 0;
    for (at, (token, _)) in list.iter().enumerate() {
        match token {
            Token::LParen | Token::LBracket | Token::LessThan => depth += 1,
            Token::RParen | Token::RBracket | Token::GreaterThan => depth -= 1,
            Token::ShiftRight => depth -= 2,
            Token::Comma if depth == 0 => {
                parameters.extend(reference_parameter(
                    &list[start..at],
                    types,
                    callable_type_parameters,
                ));
                start = at + 1;
            }
            _ => {}
        }
    }
    parameters.extend(reference_parameter(
        &list[start..],
        types,
        callable_type_parameters,
    ));
    parameters
}

/// `name: &'a mut T`, `&self`, `&mut self` or `name: Box<R>` for a type the
/// rule covers.
fn reference_parameter(
    tokens: &[Spanned],
    types: Types<'_>,
    callable_type_parameters: &BTreeSet<String>,
) -> Option<ReferenceParameter> {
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
            record_referent(&tokens, types)?
        };
        return Some(ReferenceParameter {
            name: "self".into(),
            grant: Grant::Reference { mutable, referent },
            position: position.clone(),
        });
    }
    let [(Token::Ident(name), position), (Token::Colon, _), rest @ ..] = tokens else {
        return None;
    };
    if name == "self" {
        return None;
    }
    if let Some(grant) =
        typed_value(rest, types).or_else(|| owned_value(rest, types, callable_type_parameters))
    {
        return Some(ReferenceParameter {
            name: name.clone(),
            grant,
            position: position.clone(),
        });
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
        path => record_referent(
            &path
                .iter()
                .map(|(token, _)| token.clone())
                .collect::<Vec<_>>(),
            types,
        )?,
    };
    Some(ReferenceParameter {
        name: name.clone(),
        grant: Grant::Reference { mutable, referent },
        position: position.clone(),
    })
}

/// The importer name of a plain path type, `a::b::C`.
pub(super) fn path_type_name(path: &[Token]) -> Option<String> {
    let segments = path
        .iter()
        .enumerate()
        .map(|(at, token)| match (at % 2, token) {
            (0, Token::Ident(segment)) => Some(Some(segment.as_str())),
            (1, Token::ColonColon) => Some(None),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .flatten()
        .collect::<Vec<_>>();
    if segments.is_empty() || path.len().is_multiple_of(2) {
        return None;
    }
    Some(crate::languages::rust::names::path_name(&segments))
}

/// A crate enum, or a struct of scalar fields, at `path`: `*x` names all of
/// a value of it.
fn record_referent(path: &[Token], types: Types<'_>) -> Option<Referent> {
    let name = path_type_name(path)?;
    if types.enums.contains_key(&name) {
        return Some(Referent::Value);
    }
    scalar_record(types.structs.get(&name)?, types.structs).then_some(Referent::Value)
}

/// A value of a type that declares a type resource, `Box<R>`, with its
/// type arguments' tokens. Each argument is a struct of scalar fields, whose
/// `*x` the derived clauses name whole.
fn typed_value(tokens: &[Spanned], types: Types<'_>) -> Option<Grant> {
    let [
        (Token::Ident(name), _),
        (Token::LessThan, _),
        inner @ ..,
        (Token::GreaterThan, _),
    ] = tokens
    else {
        return None;
    };
    let resource = type_resources().get(name)?;
    if abstract_type_resource(name) {
        return None;
    }
    let mut arguments = vec![Vec::new()];
    let mut depth = 0usize;
    for (token, _) in inner {
        match token {
            Token::Comma if depth == 0 => {
                arguments.push(Vec::new());
                continue;
            }
            Token::LessThan => depth += 1,
            Token::GreaterThan => depth = depth.checked_sub(1)?,
            _ => {}
        }
        arguments
            .last_mut()
            .expect("an argument")
            .push(token.clone());
    }
    if arguments.len() != resource.parameters.len()
        || !arguments.iter().all(|argument| {
            path_type_name(argument)
                .and_then(|name| types.structs.get(&name))
                .is_some_and(|layout| scalar_record(layout, types.structs))
        })
    {
        return None;
    }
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

/// A value that moves its type resource into or out of the function.
fn owned_value(
    tokens: &[Spanned],
    types: Types<'_>,
    callable_type_parameters: &BTreeSet<String>,
) -> Option<Grant> {
    if imported_value(tokens, types) {
        return Some(Grant::Owned {
            owner: tokens.iter().map(|(token, _)| token.clone()).collect(),
        });
    }
    // An instance of a generic crate struct, `m::Wrap<T>`: a path, then its
    // type arguments.
    if let [(Token::Ident(_), _), (Token::ColonColon, _), ..] = tokens
        && let Some(open) = tokens
            .iter()
            .position(|(token, _)| *token == Token::LessThan)
        && matching(tokens, open) == Some(tokens.len() - 1)
        && path_type_name(
            &tokens[..open]
                .iter()
                .map(|(token, _)| token.clone())
                .collect::<Vec<_>>(),
        )
        .is_some()
    {
        return Some(Grant::Owned {
            owner: tokens.iter().map(|(token, _)| token.clone()).collect(),
        });
    }
    // Any other crate struct, `m::Log`, whose fields may own something.
    // Its drop glue's contract states what a struct holding a box owns.
    let words = tokens
        .iter()
        .map(|(token, _)| token.clone())
        .collect::<Vec<_>>();
    if path_type_name(&words)
        .and_then(|name| types.structs.get(&name))
        .is_some_and(|layout| !layout.has_rust_drop_glue())
    {
        return Some(Grant::Owned { owner: words });
    }
    let [(Token::Ident(name), _)] = tokens else {
        return None;
    };
    // Scoped parameters can begin with an underscore. The type resource
    // writer resolves the grant to nothing for a compiler-proven Copy.
    ((crate::languages::rust::names::scoped_parameter_source(name).is_some()
        || name
            .chars()
            .next()
            .is_some_and(|first| first.is_ascii_uppercase()))
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        && rust_syntax::rust_scalar_type(name).is_none()
        && !callable_type_parameters.contains(name)
        && !types.structs.contains_key(name)
        && !types.enums.contains_key(name))
    .then(|| Grant::Owned {
        owner: vec![Token::Ident(name.clone())],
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

/// An explicit resource clause replaces the default for each parameter
/// it names, including a receiver whose loan the function returns.
pub(super) fn states_authority(clause: &[Spanned], parameter: &str) -> bool {
    clause.iter().any(|(token, _)| {
        matches!(token, Token::Ident(word)
            if matches!(word.as_str(), "owns" | "views" | "consumes" | "produces" | "projects" | "moves_in" | "moves_out" | "allocates"))
    }) && names(clause, parameter)
}

/// A field or path segment of the same spelling does not name the
/// parameter. Reading a selector in an inferred loan, like the length
/// of another vector, also states no authority over that parameter.
fn names(clause: &[Spanned], parameter: &str) -> bool {
    clause.iter().enumerate().any(|(at, (token, _))| {
        matches!(token, Token::Ident(word) if word == parameter)
            && !(at > 0
                && matches!(
                    clause[at - 1].0,
                    Token::Dot | Token::Arrow | Token::ColonColon | Token::RustLoanRead
                ))
    })
}

/// The position of an `owns` of a place reached through `parameter`, `owns
/// *x`, `owns x.f` or `owns x[a..b]`, in `clause`.
fn owned_place_of<'a>(clause: &'a [Spanned], parameter: &str) -> Option<&'a SourcePosition> {
    clause.windows(3).find_map(|window| {
        let [(Token::Ident(owns), position), first, second] = window else {
            return None;
        };
        if owns != "owns" {
            return None;
        }
        let through = match (&first.0, &second.0) {
            (Token::Star, Token::Ident(name)) => name == parameter,
            (Token::Ident(name), Token::Dot | Token::LBracket) => name == parameter,
            _ => false,
        };
        through.then_some(position)
    })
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
            // Each declared clause at the value: `self` is the parameter,
            // each type parameter its argument, `owns` the transfer. A
            // block clause, `if sizeof(R) != 0 { owns ...; }`, transfers
            // what it holds and ends at its brace.
            for clause in &resource.clauses {
                if !matches!(clause.first(), Some(Token::Ident(word)) if word == "owns" || word == "if")
                {
                    tokens.push(ident(access));
                }
                for token in clause {
                    match token {
                        Token::Ident(word) if word == "self" => tokens.push(name()),
                        Token::Ident(word) if word == "owns" => tokens.push(ident(access)),
                        Token::Ident(word) => match resource
                            .parameters
                            .iter()
                            .position(|parameter| parameter == word)
                        {
                            Some(index) => tokens.extend(arguments[index].iter().cloned()),
                            None => tokens.push(token.clone()),
                        },
                        _ => tokens.push(token.clone()),
                    }
                }
                if clause.last() != Some(&Token::RBrace) {
                    tokens.push(Token::Semicolon);
                }
            }
            return at(&parameter.position, tokens);
        }
        Grant::Owned { owner } => {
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
        let (tokens, _, _) =
            derive_reference_authority(tokens, positions, BTreeSet::new(), &structs, &enums)?;
        Ok(tokens
            .iter()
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
