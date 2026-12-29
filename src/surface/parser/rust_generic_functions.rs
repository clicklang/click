//! A Rust sidecar's generic functions, written out at each instance the
//! import declares, by rewriting the sidecar's tokens as its generic crate
//! traits are.
//!
//! A generic function's block, `fn cells::read<T: Copy>(cell: &cells::Cell<T>)
//! -> T { ... } by { ... }`, is verified once with `T` abstract. Each instance
//! a call names, `cells::read<i32>`, has the same contract at its types: the
//! instance block is the generic block's signature and clauses with the
//! instance's types for its parameters, and no proof. Writing it out, rather
//! than reading the generic contract at other types, gives each instance its
//! own struct layouts: `cells::Cell<i32>` is laid out as its fields are.
//!
//! Every other token is kept, with its position.

use super::generic_resources::abstract_parameters;
use super::rust_generic_traits::INSTANCE_SCALARS;
use super::rust_trait_objects::{Spanned, error_at, is_ident, matching, split_clauses};
use super::*;
use crate::languages::rust::names::RustDestructor;
use crate::languages::rust::standard_library::LoanObserver;
use std::borrow::Cow;

/// Read the projection from the same interface that supplies the saved
/// value. Accept only views and one equality, result == path(old(*p)).
fn observer_projection(block: &Block<'_>) -> Option<Vec<Token>> {
    let [Some(parameter)] = block.parameters_named.as_slice() else {
        return None;
    };
    let open = block
        .contract
        .iter()
        .position(|(token, _)| *token == Token::LBrace)?;
    let clauses = split_clauses(&block.contract[open + 1..block.contract.len() - 1]);
    let (claim, views) = clauses.split_last()?;
    if !views.iter().all(|clause| is_ident(clause.first(), "views"))
        || !is_ident(claim.first(), "ensures")
        || !is_ident(claim.get(1), "result")
        || !matches!(claim.get(2), Some((Token::EqualEqual, _)))
    {
        return None;
    }
    let (_, args) = function_path(claim, 2)?;
    let expected = [
        Token::LParen,
        Token::Ident("old".into()),
        Token::LParen,
        Token::Star,
        Token::Ident(parameter.clone()),
        Token::RParen,
        Token::RParen,
    ];
    claim[args..]
        .iter()
        .map(|(t, _)| t)
        .eq(&expected)
        .then(|| claim[3..args].iter().map(|(t, _)| t.clone()).collect())
}

/// Spell the same expression used by the expiry companion, preserving
/// operand grouping even when a helper substituted another calculation.
fn loan_argument(
    input: &crate::languages::rust::LoanInput,
    parameters: &[String],
    projections: &BTreeMap<LoanObserver, Vec<Token>>,
    position: &SourcePosition,
    tokens: &mut Vec<Token>,
) -> Result<(), ClickError> {
    use crate::languages::rust::{LoanInput, LoanOperator};
    crate::instrumentation::record_deterministic_work(1);
    match input {
        LoanInput::Parameter(index) => tokens.push(Token::Ident(
            parameters
                .get(*index)
                .ok_or_else(|| error_at(position, "missing returned loan parameter"))?
                .clone(),
        )),
        LoanInput::Usize(value) => tokens.push(Token::UInt64Number(*value)),
        LoanInput::Observed { receiver, observer } => {
            let path = projections
                .get(observer)
                .ok_or_else(|| error_at(position, "missing read-only loan observer projection"))?;
            tokens.extend_from_slice(path);
            tokens.extend([
                Token::LParen,
                Token::Ident("old".into()),
                Token::LParen,
                Token::RustLoanRead,
            ]);
            loan_argument(
                &LoanInput::Parameter(*receiver),
                parameters,
                projections,
                position,
                tokens,
            )?;
            tokens.extend([Token::RParen, Token::RParen]);
        }
        LoanInput::Computed(expr) => {
            tokens.push(Token::LParen);
            loan_argument(&expr.left, parameters, projections, position, tokens)?;
            tokens.push(match expr.operator {
                LoanOperator::Add => Token::Plus,
                LoanOperator::Subtract => Token::Minus,
                LoanOperator::Multiply => Token::Star,
                LoanOperator::Divide => Token::Slash,
                LoanOperator::Remainder => Token::Percent,
            });
            loan_argument(&expr.right, parameters, projections, position, tokens)?;
            tokens.push(Token::RParen);
        }
    }
    Ok(())
}

/// Write the resources of a returned loan into the *definition*, before
/// specialization. Parameter names come from the user's head. Reuse the
/// originating interface's type substitution and leave the user's own
/// logical requirements and guarantees to the ordinary proof.
pub(super) fn write_returned_loans(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    loans: &BTreeMap<String, crate::languages::rust::LoanResult>,
) -> Result<(Vec<Token>, Vec<SourcePosition>), ClickError> {
    use crate::languages::rust::{LoanPath, names, standard_library};
    if loans.is_empty() {
        return Ok((tokens, positions));
    }
    let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
    let mut library = BTreeMap::new();
    let mut heads = Vec::new();
    let mut depth = 0i32;
    for (at, (token, position)) in source.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        if depth == 0
            && is_ident(source.get(at), "fn")
            && let Some((name, mut open)) = function_path(&source, at)
        {
            if standard_library::is_library_generic(&name) {
                if let Some((_, block)) = block_at(&source, at)?
                    && library.insert(name, loan_template(block)).is_some()
                {
                    return Err(error_at(position, "duplicate library function"));
                }
            } else if let Some(loan) = loans.get(&name)
                && loan.contract_bindings().next().is_some()
            {
                if matches!(source.get(open), Some((Token::LessThan, _))) {
                    let Some(close) = matching(&source, open) else {
                        continue;
                    };
                    open = close + 1;
                }
                if matches!(source.get(open), Some((Token::LParen, _)))
                    && let Some(close) = matching(&source, open)
                    && let Some(body) = (close + 1..source.len())
                        .find(|&i| matches!(source[i].0, Token::LBrace | Token::Semicolon))
                        .filter(|&i| source[i].0 == Token::LBrace)
                {
                    heads.push((body, open, close, loan));
                }
            }
        }
        match token {
            Token::LBrace | Token::LParen | Token::LBracket => depth += 1,
            Token::RBrace | Token::RParen | Token::RBracket => depth -= 1,
            _ => {}
        }
    }
    let projections = LoanObserver::ALL
        .iter()
        .filter_map(|&observer| {
            let block = library.get(&observer.generic())?;
            Some((observer, observer_projection(block)?))
        })
        .collect();
    let mut output = Vec::with_capacity(source.len());
    let mut next = 0;
    for (body, open, close, result) in heads {
        output.extend_from_slice(&source[next..=body]);
        next = body + 1;
        let position = &source[body].1;
        let parameters = parameter_names(&source, open, close)
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| error_at(position, "name the parameters of a returned loan"))?;
        let end = matching(&source, body)
            .ok_or_else(|| error_at(position, "unterminated loan contract"))?;
        let clauses = split_clauses(&source[body + 1..end]);
        // The resolved result selects the default contracts and gives
        // each projected result and private view label the same path.
        for (path, loan) in result.contract_bindings() {
            let (generic, arguments) = names::split_type_arguments(&loan.operation);
            let block = library
                .get(&generic)
                .ok_or_else(|| error_at(position, "missing returned loan interface"))?;
            if block.parameters_named.len() != 1 + loan.arguments.len()
                || block.names.len() != arguments.len()
            {
                return Err(error_at(
                    position,
                    "returned loan interface has the wrong arity",
                ));
            }
            // Explicit authority for this loan takes the place of the default.
            // Clauses for other arguments are independent of the returned slot.
            let receiver = parameters
                .get(loan.receiver)
                .ok_or_else(|| error_at(position, "missing returned loan receiver"))?;
            if clauses.iter().any(|clause| {
                rust_reference_authority::states_authority(clause, receiver)
                    || rust_reference_authority::states_authority(clause, "result")
            }) {
                continue;
            }
            let mut bindings = BTreeMap::new();
            for (name, input) in block.parameters_named.iter().zip(loan.inputs()) {
                let name = name
                    .as_deref()
                    .ok_or_else(|| error_at(position, "unnamed library loan argument"))?;
                let mut value = Vec::new();
                loan_argument(&input, &parameters, &projections, position, &mut value)?;
                bindings.insert(name, value);
            }
            let mut contract = Vec::new();
            write_specialized_contract(&mut contract, block, &arguments, &[], bindings)?;
            let clauses = contract
                .iter()
                .position(|(t, _)| *t == Token::LBrace)
                .expect("the library block has a contract");
            for mut clause in split_clauses(&contract[clauses + 1..contract.len() - 1]) {
                let Some((Token::Ident(access), _)) = clause.first_mut() else {
                    continue;
                };
                match access.as_str() {
                    "views" | "owns" | "consumes" | "produces" => {}
                    // Only assumed interfaces can promise an opaque projection
                    // or intact transfer. The definition must prove the returned
                    // resource, including the source of a held view.
                    "projects" => {
                        *access = "produces".into();
                        if !matches!(clause.last(), Some((Token::RustLoanSource(_), _))) {
                            return Err(error_at(position, "missing source of a projected loan"));
                        }
                    }
                    "moves_out" if loan.transparent => clause[0].0 = Token::RustLoanMove,
                    "moves_out" => *access = "produces".into(),
                    "moves_in" => *access = "consumes".into(),
                    _ => continue,
                }
                for (mut token, _) in clause {
                    if let LoanPath::Field(field) = path {
                        if let Token::RustLoanSource(label) = &mut token {
                            label.push_str(&field.to_string());
                        }
                        if matches!(&token, Token::Ident(name) if name == "result") {
                            output.push((token, position.clone()));
                            output.push((Token::Dot, position.clone()));
                            token = Token::Number(field as u32);
                        }
                    }
                    output.push((token, position.clone()));
                }
                output.push((Token::Semicolon, position.clone()));
            }
        }
    }
    output.extend_from_slice(&source[next..]);
    Ok(output.into_iter().unzip())
}

/// Keep the interface's `as` and `from` binders private before substituting
/// parameters. A getter can itself take a parameter called e.g. `backing`.
fn loan_template(mut block: Block<'_>) -> Block<'_> {
    for at in 1..block.contract.len().saturating_sub(1) {
        crate::instrumentation::record_deterministic_work(1);
        if block.contract[at + 1].0 == Token::Semicolon
            && matches!(&block.contract[at - 1].0, Token::Ident(word)
                if matches!(word.as_str(), "as" | "from"))
            && let Token::Ident(name) = &block.contract[at].0
        {
            block.contract.to_mut()[at].0 = Token::RustLoanSource(name.clone());
        }
    }
    block
}

/// An instantiated extern and a collection cleanup query retain only the
/// claims of a verified function. Proofs attached to individual claims, like
/// a proof attached to the whole function, run only at the definition.
pub(super) fn instance_contract(source: &[Spanned]) -> Cow<'_, [Spanned]> {
    // A single tactic can have its own proof, as in `by step() by { ... }`.
    fn proof_end(source: &[Spanned], mut by: usize) -> Option<usize> {
        while is_ident(source.get(by), "by") {
            match source.get(by + 1..)? {
                [(Token::LBrace, _), ..] => return matching(source, by + 1),
                [(Token::Ident(_), _), (Token::LParen, _), ..] => {
                    by = matching(source, by + 2)? + 1;
                    match source.get(by)?.0 {
                        Token::Semicolon => return Some(by),
                        Token::LBrace => return matching(source, by),
                        _ => {}
                    }
                }
                _ => return None,
            }
        }
        None
    }
    let mut output = Vec::new();
    let mut start = 0;
    let mut at = 0;
    while at < source.len() {
        crate::instrumentation::record_deterministic_work(1);
        let Some(end) = proof_end(source, at) else {
            at += 1;
            continue;
        };
        output.extend_from_slice(&source[start..at]);
        output.push((Token::Semicolon, source[at].1.clone()));
        crate::instrumentation::record_deterministic_work(end - at);
        at = end + 1;
        if source
            .get(at)
            .is_some_and(|(token, _)| *token == Token::Semicolon)
        {
            at += 1;
        }
        start = at;
    }
    if start == 0 {
        return Cow::Borrowed(source);
    }
    output.extend_from_slice(&source[start..]);
    Cow::Owned(output)
}

/// A top-level generic `fn` block.
struct Block<'a> {
    /// The index after its proof, or after its clause block when it has
    /// none.
    end: usize,
    /// The index of its path's first segment.
    path_start: usize,
    /// The index of the `<` following the path.
    path_end: usize,
    /// The signature after its type parameters and the proof-free clauses.
    contract: Cow<'a, [Spanned]>,
    /// Its type parameters' names.
    names: Vec<String>,
    /// Its parameters' names, by position, `None` for one that names none,
    /// a pattern or a receiver.
    parameters_named: Vec<Option<String>>,
}

/// Each instance of a generic function, by its type arguments, with its
/// parameters' names: an instance takes its declaration's names by
/// position.
pub(super) type Instances = BTreeMap<Vec<String>, Vec<String>>;

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum ImplKey {
    Inherent(String),
    Destructor(RustDestructor),
    /// A generic crate trait implementation, by its methods' names before
    /// the method, `<Echo as Keep<T>>`.
    Trait(String),
}

/// Writes out each instance of the sidecar's generic functions, by the
/// function's importer name, at the type arguments the import declares,
/// after the generic block. A Click library generic function
/// (`library/rust/core.interface.click`), which no import has, is dropped with its
/// `extern`: only its instances are written.
/// Returns the tokens with the index of each written instance's `fn`.
#[allow(clippy::type_complexity)]
///
/// A generic struct's `impl<T: Copy> cells::Cell<T> { ... }` block is written
/// out the same way at each instance of the struct whose methods a call
/// names, `impl cells::Cell<i32> { extern fn get(&self) -> i32 { ... } }`,
/// by the struct's importer name in `impl_instances`; the written `impl`
/// token's index is returned with the `fn` ones.
pub(super) fn expand_generic_functions(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    instances: &BTreeMap<String, Instances>,
    impl_instances: &BTreeMap<ImplKey, BTreeSet<Vec<String>>>,
    enums: &crate::languages::rust::EnumInstances,
    callbacks: &mut InterfaceCallbacks,
) -> Result<(Vec<Token>, Vec<SourcePosition>, BTreeSet<usize>), ClickError> {
    let mut written = BTreeSet::new();
    let mut drops = super::rust_drop_contracts::DropContracts::default();
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut output = Vec::with_capacity(source.len());
    let mut depth = 0i32;
    let mut index = 0;
    while index < source.len() {
        if depth == 0
            && is_ident(source.get(index), "fn")
            && let Some((name, block)) = block_at(&source, index)?
        {
            let library = crate::languages::rust::standard_library::is_library_generic(&name);
            if library {
                if output
                    .last()
                    .is_some_and(|(token, _)| *token == Token::Ident("extern".into()))
                {
                    output.pop();
                }
            } else {
                output.extend(source[index..block.end].iter().cloned());
            }
            for (arguments, parameters) in instances.get(&name).into_iter().flatten() {
                if arguments.len() == block.names.len() {
                    // After its `extern`.
                    written.insert(output.len() + 1);
                    let (specialized, queries) =
                        instance(&source, index, &block, arguments, parameters)?;
                    if library && !queries.is_empty() {
                        let mut caller = name.clone();
                        for argument in arguments {
                            crate::languages::rust::names::push_type_argument(
                                &mut caller,
                                argument,
                            );
                        }
                        drops.register(&specialized, output.len(), caller, &queries)?;
                    }
                    output.extend(specialized);
                }
            }
            index = block.end;
            continue;
        }
        if depth == 0 && is_ident(source.get(index), "impl") {
            drops.implementations.push(output.len());
            if let Some((name, block)) = impl_block_at(&source, index)? {
                output.extend(source[index..block.end].iter().cloned());
                for arguments in impl_instances.get(&name).into_iter().flatten() {
                    if arguments.len() == block.arguments.len() {
                        drops.implementations.push(output.len());
                        written.insert(output.len());
                        output.extend(impl_instance(&source, index, &block, arguments));
                    }
                }
                index = block.end;
                continue;
            }
        }
        match source[index].0 {
            Token::LBrace | Token::LParen | Token::LBracket => depth += 1,
            Token::RBrace | Token::RParen | Token::RBracket => depth -= 1,
            _ => {}
        }
        output.push(source[index].clone());
        index += 1;
    }
    let (output, written) = drops.specialize(output, written, enums, callbacks)?;
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, written))
}

fn function_path(source: &[Spanned], start: usize) -> Option<(String, usize)> {
    let path_start = start + 1;
    let mut segments = Vec::new();
    let mut index = path_start;
    while let Some((Token::Ident(segment), _)) = source.get(index) {
        segments.push(segment.as_str());
        index += 1;
        if source.get(index).map(|(token, _)| token) != Some(&Token::ColonColon) {
            break;
        }
        index += 1;
    }
    (!segments.is_empty()).then(|| (crate::languages::rust::names::path_name(&segments), index))
}

/// The generic `fn` block at `start`, with the function's importer name,
/// when its type parameters are all abstract, `<T>` or `<T: Copy>`.
fn block_at(source: &[Spanned], start: usize) -> Result<Option<(String, Block<'_>)>, ClickError> {
    let path_start = start + 1;
    let Some((name, open)) = function_path(source, start) else {
        return Ok(None);
    };
    if source.get(open).map(|(token, _)| token) != Some(&Token::LessThan) {
        return Ok(None);
    }
    let Some(close) = matching(source, open) else {
        return Ok(None);
    };
    let Some(names) =
        abstract_parameters(source, open, close, |name| INSTANCE_SCALARS.contains(&name))
    else {
        return Ok(None);
    };
    let position = &source[start].1;
    if source.get(close + 1).map(|(token, _)| token) != Some(&Token::LParen) {
        return Ok(None);
    }
    let unterminated = || error_at(position, "unterminated `fn` block");
    let mut clauses_open = matching(source, close + 1).ok_or_else(unterminated)?;
    while source
        .get(clauses_open)
        .is_some_and(|(token, _)| *token != Token::LBrace && *token != Token::Semicolon)
    {
        clauses_open += 1;
    }
    if source.get(clauses_open).map(|(token, _)| token) != Some(&Token::LBrace) {
        return Ok(None);
    }
    let clauses_end = matching(source, clauses_open).ok_or_else(unterminated)?;
    let mut end = clauses_end + 1;
    if is_ident(source.get(end), "by")
        && source.get(end + 1).map(|(token, _)| token) == Some(&Token::LBrace)
    {
        end = matching(source, end + 1).ok_or_else(unterminated)? + 1;
    }
    let parameters_close = matching(source, close + 1).ok_or_else(unterminated)?;
    Ok(Some((
        name,
        Block {
            end,
            path_start,
            path_end: open,
            contract: instance_contract(&source[close + 1..=clauses_end]),
            names,
            parameters_named: parameter_names(source, close + 1, parameters_close),
        },
    )))
}

/// The name each parameter between `(` at `open` and `)` at `close` binds,
/// `x` of `x: T` or `mut x: T`, `None` for any other parameter.
fn parameter_names(source: &[Spanned], open: usize, close: usize) -> Vec<Option<String>> {
    let mut names = Vec::new();
    let mut depth = 0i32;
    let mut start = open + 1;
    for at in open + 1..=close {
        match source[at].0 {
            Token::LParen | Token::LBracket | Token::LessThan => depth += 1,
            Token::RParen | Token::RBracket | Token::GreaterThan if at < close => depth -= 1,
            Token::ShiftRight => depth -= 2,
            _ => {}
        }
        if at == close || (depth == 0 && source[at].0 == Token::Comma) {
            if start < at {
                let first = start + usize::from(is_ident(source.get(start), "mut"));
                names.push(match source.get(first..first + 2) {
                    Some([(Token::Ident(name), _), (Token::Colon, _)]) => Some(name.clone()),
                    _ => None,
                });
            }
            start = at + 1;
        }
    }
    names
}

/// A top-level generic struct's `impl` block.
struct ImplBlock<'a> {
    /// The index after its closing brace.
    end: usize,
    /// The tokens between its type parameters and its `{`: `path::Cell<T>`,
    /// `Destruct for path::Node<T>`, or `path::Keep<T> for path::Echo`.
    head: std::ops::Range<usize>,
    /// The type arguments an instance gives: the struct's, the block's
    /// parameters in the struct's order, `T` of `Cell<T>`, or the trait's.
    arguments: Vec<String>,
    /// Each method from `fn` through its proof-free clause block.
    methods: Vec<Cow<'a, [Spanned]>>,
}

/// The path at `start` with its type arguments, `path::Keep<T, i32>`: its
/// instance's importer name, the arguments, and the index after it.
fn instance_path(source: &[Spanned], start: usize) -> Option<(String, Vec<String>, usize)> {
    let mut segments = Vec::new();
    let mut index = start;
    while let Some((Token::Ident(segment), _)) = source.get(index) {
        segments.push(segment.as_str());
        index += 1;
        if source.get(index).map(|(token, _)| token) != Some(&Token::ColonColon) {
            break;
        }
        index += 1;
    }
    if segments.len() < 2 {
        return None;
    }
    let mut name = crate::languages::rust::names::path_name(&segments);
    let mut arguments = Vec::new();
    if source.get(index).map(|(token, _)| token) == Some(&Token::LessThan) {
        let close = matching(source, index)?;
        for (at, (token, _)) in source[index + 1..close].iter().enumerate() {
            match (at % 2, token) {
                (0, Token::Ident(argument)) => {
                    crate::languages::rust::names::push_type_argument(&mut name, argument);
                    arguments.push(argument.clone());
                }
                (1, Token::Comma) => {}
                _ => return None,
            }
        }
        index = close + 1;
    }
    Some((name, arguments, index))
}

/// The generic `impl` block at `start`, with its key: a struct's own methods,
/// `impl<T: Copy> path::Cell<T> { ... }`, whose type's arguments are its
/// abstract parameters, its drop glue, or a crate trait's implementation.
fn impl_block_at(
    source: &[Spanned],
    start: usize,
) -> Result<Option<(ImplKey, ImplBlock<'_>)>, ClickError> {
    let open = start + 1;
    if source.get(open).map(|(token, _)| token) != Some(&Token::LessThan) {
        return Ok(None);
    }
    let Some(close) = matching(source, open) else {
        return Ok(None);
    };
    let Some(parameters) =
        abstract_parameters(source, open, close, |name| INSTANCE_SCALARS.contains(&name))
    else {
        return Ok(None);
    };
    // `impl<T> Destruct for path::Node<T>` names the glue's struct after
    // `for`, as a crate trait's implementation names its type.
    let destruct =
        is_ident(source.get(close + 1), "Destruct") && is_ident(source.get(close + 2), "for");
    let drop = is_ident(source.get(close + 1), "Drop") && is_ident(source.get(close + 2), "for");
    let first = if destruct || drop {
        close + 3
    } else {
        close + 1
    };
    let Some((mut name, arguments, mut body_open)) = instance_path(source, first) else {
        return Ok(None);
    };
    let implements = !destruct && !drop && is_ident(source.get(body_open), "for");
    if implements {
        let Some((type_name, _, end)) = instance_path(source, body_open + 1) else {
            return Ok(None);
        };
        name = crate::languages::rust::names::trait_method_name(&type_name, &name, "");
        body_open = end;
    } else {
        let (record, _) = crate::languages::rust::names::split_type_arguments(&name);
        name = record;
        if arguments.len() != parameters.len()
            || !arguments
                .iter()
                .all(|argument| parameters.contains(argument))
        {
            return Ok(None);
        }
    }
    if arguments.is_empty() || source.get(body_open).map(|(token, _)| token) != Some(&Token::LBrace)
    {
        return Ok(None);
    }
    let position = &source[start].1;
    let unterminated = || error_at(position, "unterminated `impl` block");
    let body_close = matching(source, body_open).ok_or_else(unterminated)?;
    let mut methods = Vec::new();
    let mut at = body_open + 1;
    while at < body_close {
        if !is_ident(source.get(at), "fn") {
            return Ok(None);
        }
        let mut clauses_open = at;
        let mut parentheses = 0usize;
        while clauses_open < body_close {
            match source[clauses_open].0 {
                Token::LParen => parentheses += 1,
                Token::RParen => parentheses = parentheses.saturating_sub(1),
                Token::LBrace if parentheses == 0 => break,
                _ => {}
            }
            clauses_open += 1;
        }
        let clauses_end = matching(source, clauses_open).ok_or_else(unterminated)?;
        // A method with type parameters of its own is not written out.
        if source.get(at + 2).map(|(token, _)| token) != Some(&Token::LessThan) {
            methods.push(instance_contract(&source[at..=clauses_end]));
        }
        at = clauses_end + 1;
        if is_ident(source.get(at), "by")
            && source.get(at + 1).map(|(token, _)| token) == Some(&Token::LBrace)
        {
            at = matching(source, at + 1).ok_or_else(unterminated)? + 1;
        }
    }
    let key = if destruct {
        ImplKey::Destructor(RustDestructor::Glue(name))
    } else if drop {
        ImplKey::Destructor(RustDestructor::Drop(name))
    } else if implements {
        ImplKey::Trait(name)
    } else {
        ImplKey::Inherent(name)
    };
    Ok(Some((
        key,
        ImplBlock {
            end: body_close + 1,
            head: close + 1..body_open,
            arguments,
            methods,
        },
    )))
}

/// The instance block of the generic struct `impl` block at `start` at
/// `arguments`: `impl path::Cell<i32> { extern fn ... }`, each method's
/// signature and clauses with each type parameter read as its argument.
fn impl_instance(
    source: &[Spanned],
    start: usize,
    block: &ImplBlock<'_>,
    arguments: &[String],
) -> Vec<Spanned> {
    let position = source[start].1.clone();
    let substitution = block
        .arguments
        .iter()
        .zip(arguments)
        .collect::<BTreeMap<_, _>>();
    let substituted = |(token, position): &Spanned| match token {
        Token::Ident(word) if substitution.contains_key(word) => {
            (Token::Ident(substitution[word].clone()), position.clone())
        }
        token => (token.clone(), position.clone()),
    };
    let mut tokens = vec![source[start].clone()];
    tokens.extend(source[block.head.clone()].iter().map(substituted));
    tokens.push((Token::LBrace, position.clone()));
    for method in &block.methods {
        tokens.push((Token::Ident("extern".into()), method[0].1.clone()));
        tokens.extend(method.iter().map(substituted));
    }
    tokens.push((Token::RBrace, position));
    tokens
}

/// The values an instance moves in or out that own something at its type
/// arguments: each by-value parameter and a result whose type, read at the
/// arguments, is a box, `x: T` at `T = Box<u32>`, or an instance of a generic
/// crate struct, `w: m::Wrap<T>`, with the access its contract takes,
/// `consumes` or `produces`, the type's spelling and the value's name in the
/// instance. The type resource writer reads a struct instance that owns
/// nothing as no clause. A generic contract whose resource clause names the
/// value states what it owns itself and needs none.
fn moved_boxes(
    source: &[Spanned],
    substitution: &BTreeMap<&String, &String>,
    parameters: &[String],
) -> Vec<(&'static str, String, String)> {
    // The type `ty` at the arguments, when a value of it owns something.
    let owning = |ty: &[Spanned]| {
        let mut spelled = String::new();
        let mut substituted = false;
        for (token, _) in ty {
            match token {
                Token::Ident(word) => {
                    if let Some(argument) = substitution
                        .iter()
                        .find(|(parameter, _)| parameter.as_str() == word)
                        .map(|(_, argument)| argument)
                    {
                        substituted = true;
                        spelled.push_str(&crate::languages::rust::names::contract_type_argument(
                            argument,
                        ));
                    } else {
                        spelled.push_str(word);
                    }
                }
                Token::ColonColon => spelled.push_str("::"),
                Token::LessThan => spelled.push('<'),
                Token::GreaterThan => spelled.push('>'),
                Token::ShiftRight => spelled.push_str(">>"),
                Token::Comma => spelled.push_str(", "),
                _ => return None,
            }
        }
        let generic_struct = matches!(ty, [(Token::Ident(_), _), (Token::ColonColon, _), ..])
            && ty.iter().any(|(token, _)| *token == Token::LessThan);
        let boxed = spelled.starts_with("Box<") || generic_struct_spelling(&spelled);
        (substituted && (boxed || generic_struct)).then_some(spelled)
    };
    let clauses = source
        .iter()
        .position(|(token, _)| *token == Token::LBrace)
        .map_or(&source[..0], |brace| &source[brace + 1..]);
    // A resource clause of the generic contract naming `value`.
    let written = |value: &str| {
        super::rust_trait_objects::split_clauses(clauses)
            .iter()
            .filter(|clause| {
                matches!(clause.first(), Some((Token::Ident(word), _))
                    if matches!(word.as_str(), "owns" | "views" | "consumes" | "produces" | "projects" | "moves_in" | "moves_out"))
            })
            .any(|clause| {
                clause.iter().enumerate().any(|(at, (token, _))| {
                    matches!(token, Token::Ident(word) if word == value)
                        && !(at > 0
                            && matches!(
                                clause[at - 1].0,
                                Token::Dot | Token::Arrow | Token::ColonColon
                            ))
                })
            })
    };
    let mut moved = Vec::new();
    let open = 0;
    let Some(close) = matching(source, open) else {
        return moved;
    };
    let mut position = 0usize;
    let mut start = open + 1;
    let mut depth = 0i32;
    for at in open + 1..=close {
        match source[at].0 {
            Token::LParen | Token::LBracket | Token::LessThan => depth += 1,
            Token::RParen | Token::RBracket | Token::GreaterThan if at < close => depth -= 1,
            Token::ShiftRight => depth -= 2,
            _ => {}
        }
        if at == close || (depth == 0 && source[at].0 == Token::Comma) {
            let first = start + usize::from(is_ident(source.get(start), "mut"));
            if let Some([(Token::Ident(name), _), (Token::Colon, _)]) = source.get(first..first + 2)
                && first + 2 < at
                && let Some(spelled) = owning(&source[first + 2..at])
                && !written(name)
            {
                let value = parameters
                    .get(position)
                    .cloned()
                    .unwrap_or_else(|| name.clone());
                moved.push(("consumes", spelled, value));
            }
            if start < at {
                position += 1;
            }
            start = at + 1;
        }
    }
    if source.get(close + 1).map(|(token, _)| token) == Some(&Token::Arrow)
        && let Some(body) = (close + 2..source.len()).find(|&at| source[at].0 == Token::LBrace)
        && let Some(spelled) = owning(&source[close + 2..body])
        && !written("result")
    {
        moved.push(("produces", spelled, "result".to_string()));
    }
    moved
}

/// Whether a type spelled as Rust writes it, `m::Wrap<Box<u32>>`, is an
/// instance of a crate type: a path with type arguments.
fn generic_struct_spelling(spelled: &str) -> bool {
    spelled
        .split('<')
        .next()
        .is_some_and(|path| path.contains("::"))
        && spelled.contains('<')
}

/// The instance block of the generic `fn` block at `start` at `arguments`:
/// `extern fn path<i32>(...) -> ... { ... }`, its signature and clauses with
/// each type parameter read as its argument and each parameter renamed to
/// the instance's `parameters`, by position.
fn instance(
    source: &[Spanned],
    start: usize,
    block: &Block<'_>,
    arguments: &[String],
    parameters: &[String],
) -> Result<(Vec<Spanned>, Vec<usize>), ClickError> {
    let position = source[start].1.clone();
    // A block names its declaration's parameters, which an instance may
    // name otherwise; a count that differs is the signature check's.
    let renaming = if block.parameters_named.len() == parameters.len() {
        block
            .parameters_named
            .iter()
            .zip(parameters)
            .filter_map(|(generic, instance)| {
                generic
                    .as_ref()
                    .filter(|generic| *generic != instance)
                    .map(|generic| (generic.as_str(), vec![Token::Ident(instance.clone())]))
            })
            .collect::<BTreeMap<_, _>>()
    } else {
        BTreeMap::new()
    };
    // The instance has no body of its own: its contract is an `extern fn`'s.
    let mut tokens = vec![
        (Token::Ident("extern".into()), position.clone()),
        source[start].clone(),
    ];
    tokens.extend(source[block.path_start..block.path_end].iter().cloned());
    tokens.push((Token::LessThan, position.clone()));
    for (at, argument) in arguments.iter().enumerate() {
        if at > 0 {
            tokens.push((Token::Comma, position.clone()));
        }
        tokens.push((Token::Ident(argument.clone()), position.clone()));
    }
    tokens.push((Token::GreaterThan, position.clone()));
    let queries = write_specialized_contract(&mut tokens, block, arguments, parameters, renaming)?;
    Ok((tokens, queries))
}

/// Substitute the types and argument bindings into the proof-free
/// contract. An ordinary instance renames parameters. A returned loan
/// can also supply an expression over the parameters. Record the positions
/// of cleanup queries from the template, never from a substituted type.
fn write_specialized_contract(
    tokens: &mut Vec<Spanned>,
    block: &Block<'_>,
    arguments: &[String],
    parameters: &[String],
    renaming: BTreeMap<&str, Vec<Token>>,
) -> Result<Vec<usize>, ClickError> {
    let mut queries = Vec::new();
    let substitution = block
        .names
        .iter()
        .zip(arguments)
        .collect::<BTreeMap<_, _>>();
    // Only free parameter names can be captured. A loan substitution
    // can also contain a qualified projection and the old(...) operator.
    let mut reserved = BTreeSet::new();
    for value in renaming.values() {
        for (i, token) in value.iter().enumerate() {
            if let Token::Ident(name) = token
                && !matches!(value.get(i + 1), Some(Token::ColonColon | Token::LParen))
            {
                reserved.insert(name.as_str());
            }
        }
    }
    let contract = &block.contract;
    let moved = moved_boxes(contract, &substitution, parameters);
    for (at, (token, position)) in contract.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        // What a value moved in or out owns, `T(x)`, which a generic
        // function's contract leaves unwritten, is written at a box argument
        // as that box's type resource, `consumes Box<u32>(x);`.
        if at + 1 == contract.len() {
            for (access, boxed, value) in &moved {
                let (spelled, _) =
                    tokenizer::tokenize(&format!("{access} {boxed}({value});"), None).map_err(
                        |_| error_at(position, format!("type argument `{boxed}` is no Rust type")),
                    )?;
                tokens.extend(spelled.into_iter().map(|token| (token, position.clone())));
            }
        }
        // A field or path segment of a parameter's spelling is not the
        // parameter.
        let member = at > 0
            && matches!(
                contract[at - 1].0,
                Token::Dot | Token::Arrow | Token::ColonColon
            );
        if !member
            && is_ident(contract.get(at), "drop_ready")
            && matches!(contract.get(at + 1), Some((Token::LessThan, _)))
        {
            queries.push(tokens.len());
        }
        // A crate struct argument, named by the importer's encoded name in
        // the head, is read in the clauses at its path, `crate_name::Pair`,
        // and a box argument as its type, `Box<u32>`.
        if let Token::Ident(word) = token
            && let Some(argument) = substitution.get(word)
            && let spelled = crate::languages::rust::names::contract_type_argument(argument)
            && (spelled.contains("::") || spelled != argument.as_str())
        {
            // The path's type arguments, `generic_stack::Node<T>`, are
            // tokens of their own.
            let (spelled, _) = tokenizer::tokenize(&spelled, None).map_err(|_| {
                error_at(
                    position,
                    format!("type argument `{spelled}` is no Rust type"),
                )
            })?;
            tokens.extend(spelled.into_iter().map(|token| (token, position.clone())));
            continue;
        }
        tokens.push(match token {
            Token::Ident(word) if substitution.contains_key(word) => {
                (Token::Ident(substitution[word].clone()), position.clone())
            }
            Token::Ident(word) if !member && renaming.contains_key(word.as_str()) => {
                let value = &renaming[word.as_str()];
                crate::instrumentation::record_deterministic_work(value.len());
                tokens.extend(value.iter().cloned().map(|token| (token, position.clone())));
                continue;
            }
            Token::Ident(word) if !member && reserved.contains(word.as_str()) => {
                return Err(error_at(
                    position,
                    format!(
                        "the instance names a parameter `{word}`, which the generic function's \
                         contract already uses; rename that parameter in the contract"
                    ),
                ));
            }
            token => (token.clone(), position.clone()),
        });
    }
    Ok(queries)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_generic_functions/tests.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The source with each generic function's instances written out, by
    /// path, type arguments and parameter names, as words.
    fn expand(source: &str, instances: &[(&[&str], &[&str], &[&str])]) -> String {
        try_expand(source, instances).unwrap()
    }

    fn try_expand(
        source: &str,
        instances: &[(&[&str], &[&str], &[&str])],
    ) -> Result<String, ClickError> {
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let mut map = BTreeMap::<String, Instances>::new();
        for (path, arguments, parameters) in instances {
            map.entry(crate::languages::rust::names::path_name(path))
                .or_default()
                .insert(
                    arguments.iter().map(|a| a.to_string()).collect(),
                    parameters.iter().map(|p| p.to_string()).collect(),
                );
        }
        let (tokens, _, _) = expand_generic_functions(
            tokens,
            positions,
            &map,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &mut InterfaceCallbacks::new(),
        )?;
        Ok(tokens
            .iter()
            .map(|token| match token {
                Token::Ident(word) => word.clone(),
                token => token.describe(),
            })
            .collect::<Vec<_>>()
            .join(" "))
    }

    #[test]
    fn a_collection_requires_every_guard_for_the_same_element() {
        let owner = crate::languages::rust::names::path_name(&["items", "State"]);
        let written = expand(
            "fn Vec::drop<T>(v: Vec<T>) {
                consumes Vec<T>(v);
                requires forall (i: usize) { i < len(v) implies drop_ready<T>(get(v, i)) };
            }
            impl Destruct for items::State {
                fn drop_glue(self) {
                    requires self != items::State::Pending;
                    requires self == items::State::Ready();
                    ensures true by { step_until(function.exit); }
                }
            }",
            &[(&["Vec", "drop"], &[&owner], &["v"])],
        );
        let (contract, _) = written.split_once("impl ").unwrap();
        assert_eq!(contract.matches("get").count(), 2, "{contract}");
        assert!(contract.contains("Pending `)` and `(` get"), "{contract}");
        assert!(contract.contains("Ready"), "{contract}");
        assert!(!contract.contains("step_until"), "{contract}");
        assert!(written.contains("step_until"), "{written}");
        assert!(!contract.contains("self"), "{contract}");
    }

    #[test]
    fn nested_cleanup_uses_the_interfaces_bound_and_projection() {
        use crate::languages::rust::names::{path_name, vec_type_name};
        let flag = path_name(&["items", "Flag"]);
        let row = vec_type_name(&flag);
        let written = expand(
            "fn Vec::drop<T>(bag: Vec<T>) {
                consumes Vec<T>(bag);
                requires forall (element_index0: usize) {
                    element_index0 < model::limit(bag) implies drop_ready<T>(model::pick(element_index0, bag))
                };
            }
            impl Destruct for items::Flag {
                fn drop_glue(self) { requires self != items::Flag::Pending; }
            }",
            &[
                (&["Vec", "drop"], &[&flag], &["row"]),
                (&["Vec", "drop"], &[&row], &["rows"]),
            ],
        );
        // The outer projection supplies both the inner bound and the
        // receiver of the inner projection. Neither captures the index.
        assert_eq!(written.matches("model `::` limit").count(), 3, "{written}");
        assert_eq!(written.matches("model `::` pick").count(), 4, "{written}");
        assert!(
            written.contains("pick `(` element_index0 `,` rows `)`"),
            "{written}"
        );
        assert_eq!(
            written.matches("element_index0 `:`").count(),
            2,
            "{written}"
        );
        assert!(!written.contains("bag"), "{written}");
    }

    #[test]
    fn composing_a_drop_cannot_discard_an_additional_requirement() {
        let err = try_expand(
            "fn Vec::drop<T>(v: Vec<T>) {
                consumes Vec<T>(v);
                requires forall (i: usize) { i < len(v) implies drop_ready<T>(get(v, i)) };
                requires false;
            }
            impl Destruct for Flag { fn drop_glue(self) { ensures true; } }",
            &[(&["Vec", "drop"], &["Flag"], &["v"])],
        )
        .unwrap_err();
        assert!(
            err.report().contains("one indexed drop_ready requirement"),
            "{}",
            err.report()
        );
    }

    #[test]
    fn a_type_argument_cannot_introduce_a_cleanup_query() {
        use crate::languages::rust::names::{path_name, push_type_argument};
        let mut owner = path_name(&["values", "drop_ready"]);
        push_type_argument(&mut owner, "u32");
        let written = expand(
            "fn Vec::new<T>() -> Vec<T> { produces Vec<T>(result); }",
            &[(&["Vec", "new"], &[&owner], &[])],
        );
        assert!(written.contains("drop_ready"), "{written}");
    }

    // A user's generic function is kept, and its instance takes the
    // instance's parameter names by position; a field of the same spelling
    // keeps its name.
    #[test]
    fn an_instance_takes_its_parameter_names_by_position() {
        let written = expand(
            "fn cells::read<T: Copy>(c: &cells::Cell<T>) -> T { ensures result == (*c).c; }",
            &[(&["cells", "read"], &["i32"], &["cell"])],
        );
        assert!(written.starts_with("fn cells `::` read `<` T `:` Copy `>`"));
        assert!(
            written.ends_with(
                "extern fn cells `::` read `<` i32 `>` `(` cell `:` `&` cells `::` Cell `<` i32 \
                 `>` `)` `->` i32 `{` ensures result `==` `(` `*` cell `)` `.` c `;` `}`"
            ),
            "{written}"
        );
    }

    #[test]
    fn an_observer_needs_a_total_projection_of_its_entry_value() {
        for clause in [
            "requires true; ensures result == model::size(old(*v));",
            "owns *v; ensures result == model::size(old(*v));",
            "views *v; ensures result == model::size(*v);",
            "views *v; ensures result == model::size(old(*other));",
            "views *v; ensures result >= model::size(old(*v));",
        ] {
            let source = format!("fn Vec::len<T>(v: &Vec<T>) -> usize {{ {clause} }}");
            let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
            let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
            let (_, block) = block_at(&source, 0).unwrap().unwrap();
            assert!(observer_projection(&block).is_none(), "{clause}");
        }
    }

    // A generic implementation of a crate trait is written out at each
    // instance of the trait it covers; another of the same type and trait,
    // `Pick<U, u8>`, is not.
    #[test]
    fn a_trait_implementation_is_written_at_each_instance_of_its_trait() {
        let (tokens, positions) = tokenizer::tokenize(
            "impl<T> m::Pick<T, i32> for m::Wrap<T> {
                fn pick(&self, a: T, b: i32) -> T { ensures result == a; } by { step(); }
            }
            impl<U> m::Pick<U, u8> for m::Wrap<U> {
                fn pick(&self, a: U, b: u8) -> U { ensures result == a; }
            }",
            None,
        )
        .unwrap();
        let name = |path: &[&str], arguments: &[&str]| {
            let mut name = crate::languages::rust::names::path_name(path);
            for argument in arguments {
                crate::languages::rust::names::push_type_argument(&mut name, argument);
            }
            name
        };
        let key = ImplKey::Trait(crate::languages::rust::names::trait_method_name(
            &name(&["m", "Wrap"], &["T"]),
            &name(&["m", "Pick"], &["T", "i32"]),
            "",
        ));
        let instances =
            BTreeMap::from([(key, BTreeSet::from([vec!["bool".into(), "i32".into()]]))]);
        let (tokens, _, written) = expand_generic_functions(
            tokens,
            positions,
            &BTreeMap::new(),
            &instances,
            &BTreeMap::new(),
            &mut InterfaceCallbacks::new(),
        )
        .unwrap();
        let externs = tokens
            .iter()
            .filter(|token| **token == Token::Ident("extern".into()))
            .count();
        assert_eq!(externs, 1);
        let [at] = written.into_iter().collect::<Vec<_>>()[..] else {
            panic!("one written instance");
        };
        let words = tokens[at..]
            .iter()
            .map(|token| match token {
                Token::Ident(word) => word.clone(),
                token => token.describe(),
            })
            .collect::<Vec<_>>()
            .join(" ");
        assert!(
            words.starts_with(
                "impl m `::` Pick `<` bool `,` i32 `>` for m `::` Wrap `<` bool `>` `{` extern fn \
                 pick `(` `&` self `,` a `:` bool `,` b `:` i32 `)` `->` bool `{` ensures result \
                 `==` a `;` `}` `}`"
            ),
            "{words}"
        );
    }

    #[test]
    fn an_instance_keeps_each_claim_without_the_generic_clause_proof() {
        let written = expand(
            "fn m::take<T>(x: T) -> T {
                ensures result == x by { step() by { close(); } close(); }
                ensures result == x by close();
                ensures true by step() by { close(); }
            }",
            &[(&["m", "take"], &["u32"], &["value"])],
        );
        let (generic, instance) = written.split_once("extern fn").unwrap();
        assert!(generic.contains("step"));
        assert!(!instance.contains("by"), "{instance}");
        assert!(instance.ends_with(
            "`{` ensures result `==` value `;` ensures result `==` value `;` ensures true `;` `}`"
        ), "{instance}");
    }

    // A Click library generic function is dropped with its `extern`: only
    // its instances are written, and with none nothing is.
    #[test]
    fn a_library_generic_function_is_dropped_with_its_extern() {
        let source = "extern fn slice::swap<T>(s: &mut [T], a: usize, b: usize) { owns *s; } \
                      extern fn other(x: u32) { }";
        assert_eq!(
            expand(source, &[]),
            "extern fn other `(` x `:` u32 `)` `{` `}`"
        );
        assert_eq!(
            expand(source, &[(&["slice", "swap"], &["u8"], &["xs", "a", "b"])]),
            "extern fn slice `::` swap `<` u8 `>` `(` xs `:` `&` mut `[` u8 `]` `,` a `:` usize \
             `,` b `:` usize `)` `{` owns `*` xs `;` `}` extern fn other `(` x `:` u32 `)` `{` `}`"
        );
    }
}
