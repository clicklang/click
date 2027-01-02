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

use super::contract_bindings::{Binding, ContractPart, Syntax, bind};
use super::contract_types::ContractType;
use super::generic_resources::abstract_parameters;
use super::rust_generic_traits::INSTANCE_SCALARS;
use super::rust_trait_objects::{Spanned, error_at, is_ident, matching, split_clauses};
use super::*;
use crate::languages::rust::LoanInput;
use crate::languages::rust::names::RustDestructor;
use crate::languages::rust::standard_library::LoanObserver;
use std::borrow::Cow;
use std::sync::Arc;

mod declarations;
mod returned;
use returned::LoanContracts;

/// Read the projection from the same interface that supplies the saved
/// value. Accept only views and one equality, result == path(old(*p)).
fn observer_projection(block: &Block<'_>) -> Option<String> {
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
    let (path, args) = function_path(claim, 2)?;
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
        .then(|| crate::languages::rust::names::display_rust_names(&path).into_owned())
}

/// Keep the same typed input as the expiry operation until the ordinary
/// contract parser needs its term. In particular there is no arithmetic
/// string to reparse, or free identifier in a selector to capture.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::surface) struct BoundInput {
    input: LoanInput,
    alternative: Option<(usize, LoanInput)>,
    parameters: Arc<[String]>,
    projections: Arc<BTreeMap<LoanObserver, String>>,
}

impl BoundInput {
    pub(super) fn term(&self, parser: &mut Parser) -> Result<SyntaxTerm, ClickError> {
        let first = self.lower(parser, &self.input)?;
        let Some((guard, other)) = &self.alternative else {
            return Ok(first);
        };
        Ok(SyntaxTerm::If {
            condition: Box::new(SyntaxProposition::Comparison {
                left: self.lower(parser, &LoanInput::Parameter(*guard))?,
                operator: ComparisonOperator::Equal,
                right: crate::surface::bool_literal(true),
            }),
            then_branch: Box::new(first),
            else_branch: Box::new(self.lower(parser, other)?),
        })
    }

    fn lower(&self, parser: &mut Parser, input: &LoanInput) -> Result<SyntaxTerm, ClickError> {
        use crate::languages::rust::LoanOperator;
        crate::instrumentation::record_deterministic_work(1);
        Ok(match input {
            LoanInput::Parameter(slot) => {
                let name = self
                    .parameters
                    .get(*slot)
                    .ok_or_else(|| parser.error("missing returned loan parameter"))?;
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone().into()))
            }
            LoanInput::Usize(value) => SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint64_literal(*value),
            ),
            LoanInput::Observed { receiver, observer } => {
                let name = self
                    .projections
                    .get(observer)
                    .ok_or_else(|| parser.error("missing read-only loan observer projection"))?;
                let receiver = self.lower(parser, &LoanInput::Parameter(*receiver))?;
                let entry = SyntaxTerm::Old(Box::new(parser.rust_load_of(&receiver)?));
                SyntaxTerm::Call {
                    name: name.clone(),
                    arguments: vec![entry].into(),
                }
            }
            LoanInput::Computed(expr) => {
                let op = match expr.operator {
                    LoanOperator::Add => SyntaxTerm::Add,
                    LoanOperator::Subtract => SyntaxTerm::Subtract,
                    LoanOperator::Multiply => SyntaxTerm::Multiply,
                    LoanOperator::Divide => SyntaxTerm::Divide,
                    LoanOperator::Remainder => SyntaxTerm::Remainder,
                };
                op(
                    Box::new(self.lower(parser, &expr.left)?),
                    Box::new(self.lower(parser, &expr.right)?),
                )
            }
        })
    }
}

/// Express the same projection as the expiry in ordinary contract terms.
/// Fresh pattern binders cannot capture a wrapper parameter. Specializing
/// a generic contract changes the types of the fields, never their paths.
pub(super) fn projected_result(
    parser: &mut Parser,
    path: &crate::languages::rust::LoanPath,
) -> Result<SyntaxTerm, ClickError> {
    use crate::kernel::ProjectionCase;
    let mut value = parser.c_variable_expression("result".into())?;
    for field in &path.fields {
        crate::instrumentation::record_deterministic_work(1);
        value = crate::surface::tuples::projection(value, field.arity, field.index);
    }
    if let Some(variants) = &path.variants {
        let nodes = &variants.nodes;
        let carrier = &variants.carrier;
        let wrap = |arguments: Vec<SyntaxTerm>| {
            let (ty, variant) = carrier.constructor(!arguments.is_empty())?;
            Some(SyntaxTerm::AlgebraicConstructor {
                algebraic_type: AlgebraicTypeApplication {
                    name: ty.datatype.clone(),
                    arguments: Vec::new(),
                    rigid: false,
                },
                variant: variant.into(),
                arguments,
            })
        };
        let matched = |scrutinee, arms| SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms,
        };
        let arms = ProjectionCase::build_arms(
            nodes,
            |node| (node.variants.len() == node.cases.len()).then_some(node.cases.as_ref()),
            |node, index, case| {
                let (variant, arity) = &node.variants[index];
                crate::instrumentation::record_deterministic_work(*arity);
                let bindings = (0..*arity)
                    .map(|_| SurfaceBinder::fresh())
                    .collect::<Vec<_>>();
                let body = match case {
                    ProjectionCase::Empty => wrap(Vec::new())?,
                    ProjectionCase::Pass(field) => bindings.get(field)?.reference(),
                    ProjectionCase::Wrap(field) => wrap(vec![bindings.get(field)?.reference()])?,
                    ProjectionCase::Nested {
                        field,
                        node: (_, arms),
                    } => matched(bindings.get(field)?.reference(), arms),
                };
                Some(AlgebraicMatchArm {
                    type_name: node.datatype.clone(),
                    variant: variant.clone(),
                    bindings,
                    body,
                })
            },
        )
        .ok_or_else(|| parser.error("invalid loan projection"))?;
        value = matched(value, arms);
    }
    Ok(value)
}

/// Write the resources of a returned loan into the *definition*, before
/// specialization. Parameter names come from the user's head. Reuse the
/// originating interface's type substitution and leave the user's own
/// logical requirements and guarantees to the ordinary proof.
pub(super) fn write_returned_loans(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    loans: &BTreeMap<String, crate::languages::rust::LoanResult>,
    declarations: &crate::languages::rust::LoanDeclarations,
) -> Result<(Vec<Token>, Vec<SourcePosition>), ClickError> {
    use crate::languages::rust::standard_library;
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
            && let Some((name, open)) = function_path(&source, at)
        {
            if standard_library::is_library_generic(&name) {
                if let Some((_, block)) = block_at(&source, at)?
                    && library.insert(name, loan_template(block)).is_some()
                {
                    return Err(error_at(position, "duplicate library function"));
                }
            } else if let Some(loan) = loans.get(&name)
                && let Some((open, close, body)) = declarations::header(&source, open)
            {
                heads.push((
                    body,
                    open,
                    close,
                    loan,
                    declarations.get(&name).and_then(Option::as_ref),
                ));
            }
        }
        match token {
            Token::LBrace | Token::LParen | Token::LBracket => depth += 1,
            Token::RBrace | Token::RParen | Token::RBracket => depth -= 1,
            _ => {}
        }
    }
    let projections = Arc::new(
        LoanObserver::all()
            .filter_map(|observer| {
                let block = library.get(&observer.generic())?;
                Some((observer, observer_projection(block)?))
            })
            .collect::<BTreeMap<_, _>>(),
    );
    let mut output = Vec::with_capacity(source.len());
    let mut next = 0;
    for (body, open, close, result, prepared) in heads {
        output.extend_from_slice(&source[next..=body]);
        next = body + 1;
        let position = &source[body].1;
        let parameters: Arc<[String]> = parameter_names(&source, open, close)
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| error_at(position, "name the parameters of a returned loan"))?
            .into();
        let end = matching(&source, body)
            .ok_or_else(|| error_at(position, "unterminated loan contract"))?;
        let (written, spans) = declarations::read(&source, body, end, &parameters)?;
        if prepared != written.as_ref() {
            return Err(error_at(
                position,
                "returned loan declaration differs from the prepared Rust import",
            ));
        }
        if written.is_none()
            && position
                .origin
                .as_ref()
                .is_some_and(|o| o.filename.ends_with(".interface.click"))
        {
            return Err(error_at(
                position,
                "missing returned loan declaration in the interface (expected `loan result from ...;`)",
            ));
        }
        let clauses = split_clauses(&source[body + 1..end]);
        let stated = rust_reference_authority::StatedAuthority::read(&clauses);
        // Sibling projections share the exact input view, including
        // its private label. Every output still carries its own hold.
        let mut views = BTreeMap::new();
        let contracts = LoanContracts {
            library: &library,
            position,
            parameters: parameters.clone(),
            projections: projections.clone(),
        };
        for loan in result.contract_bindings() {
            // Explicit authority for this loan takes the place of the default.
            let receiver = parameters
                .get(loan.receiver)
                .ok_or_else(|| error_at(position, "missing returned loan receiver"))?;
            if stated.contains(receiver) || stated.contains("result") {
                continue;
            }
            let mut view_index = 0;
            for clause in contracts.opening(loan, result)? {
                if matches!(clause.first(), Some(Token::Ident(access)) if access == "views") {
                    let key = (loan.receiver, view_index);
                    view_index += 1;
                    if let Some(previous) = views.insert(key, clause.clone()) {
                        if previous != clause {
                            return Err(error_at(
                                position,
                                "incompatible input views for returned loans",
                            ));
                        }
                        continue;
                    }
                }
                for mut token in clause {
                    if let Token::RustLoanSource(label) = &mut token
                        && matches!(result, crate::languages::rust::LoanResult::Fields(_))
                    {
                        label.push('.');
                        label.push_str(&loan.receiver.to_string());
                    }
                    output.push((token, position.clone()));
                }
                output.push((Token::Semicolon, position.clone()));
            }
        }
        for span in spans {
            output.extend_from_slice(&source[next..span.start]);
            next = span.end;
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
            block.bindings[at] = Binding::Literal;
        }
    }
    block
}

/// An instantiated extern retains the claims of a verified function.
/// Termination measures and proofs (per claim or for the whole function)
/// belong to the checked definition. Remove them once, before binding
/// parameters or writing out any instances.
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
    let mut depth = 0;
    let mut clause = 0;
    while at < source.len() {
        crate::instrumentation::record_deterministic_work(1);
        // Only a whole clause can be a measure. A parameter, field or
        // nested expression can use the same spelling.
        match source[at].0 {
            Token::LBrace | Token::LParen | Token::LBracket => {
                if depth == 0 && source[at].0 == Token::LBrace {
                    clause = at + 1;
                }
                depth += 1;
            }
            Token::RBrace | Token::RParen | Token::RBracket => depth -= 1,
            Token::Semicolon if depth == 1 => {
                if is_ident(source.get(clause), "decreases") {
                    output.extend_from_slice(&source[start..clause]);
                    start = at + 1;
                }
                clause = at + 1;
            }
            _ => {}
        }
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
        clause = at;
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
    /// Bind each occurrence once, before any instance substitutes terms.
    bindings: Vec<Binding>,
    /// Its type parameters' names.
    names: Vec<String>,
    /// Its parameters' names, by position, `None` for one that names none,
    /// a pattern or a receiver.
    parameters_named: Vec<Option<String>>,
}

/// Each instance of a generic function, by its type arguments, with its
/// parameters' names when present. A signature-only instance keeps
/// the names already bound in the contract.
pub(super) type Instances = BTreeMap<Vec<String>, Option<Vec<String>>>;

/// Index the compiler's exact method target by the receiver's arguments,
/// the method identifier and its own arguments (empty for a plain method).
pub(super) type ImplInstances = BTreeMap<Vec<String>, MethodInstances>;
type MethodInstances = BTreeMap<String, BTreeMap<Vec<String>, String>>;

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
/// token's index is returned with the `fn` ones. A method with type parameters
/// of its own is written at each of its instances in that block, `extern fn
/// put<u8>(...)`, for a struct that is not generic too.
pub(super) fn expand_generic_functions(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    instances: &BTreeMap<String, Instances>,
    impl_instances: &BTreeMap<ImplKey, ImplInstances>,
    parameters: &mut rust_type_resources::TypeParameters,
    drop_types: super::rust_drop_contracts::DropTypes<'_>,
    callbacks: &mut InterfaceCallbacks,
) -> Result<
    (
        Vec<Token>,
        Vec<SourcePosition>,
        BTreeSet<usize>,
        program_predicates::Selections,
    ),
    ClickError,
> {
    use crate::languages::rust::names;
    let mut written = BTreeSet::new();
    // Record the caller's free parameters when emitting the instance.
    // Both consuming operations and resource elaboration need this scope.
    let mut register = |at, arguments: &[String]| {
        written.insert(at);
        rust_type_resources::bind_instance_arguments(
            &mut parameters.declared,
            arguments,
            drop_types.records,
            drop_types.enums,
        );
    };
    let mut drops = super::rust_drop_contracts::DropContracts::default();
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut output = Vec::with_capacity(source.len());
    let mut depth = 0i32;
    let mut logical = None;
    let mut index = 0;
    while index < source.len() {
        if depth == 0
            && let [(Token::Ident(kind), _), (Token::Ident(_), _), ..] = &source[index..]
            && matches!(
                kind.as_str(),
                "bound" | "instance" | "predicate" | "theorem" | "function" | "resource"
            )
        {
            logical = Some(output.len());
        }
        if depth == 0
            && logical.is_none()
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
                    register(output.len() + 1, arguments);
                    let parameters = parameters.as_deref();
                    let specialized = instance(&source, index, &block, arguments, parameters)?;
                    let mut caller = name.clone();
                    for argument in arguments {
                        names::push_type_argument(&mut caller, argument);
                    }
                    drops.instance(
                        caller,
                        &name,
                        arguments,
                        parameters.unwrap_or_default(),
                        output.len()..output.len() + specialized.len(),
                    )?;
                    output.extend(specialized);
                }
            }
            index = block.end;
            continue;
        }
        if depth == 0 && logical.is_none() && is_ident(source.get(index), "impl") {
            drops.implementations.push(output.len());
            if let Some((name, block)) = impl_block_at(&source, index)? {
                output.extend(source[index..block.end].iter().cloned());
                for (arguments, methods) in impl_instances.get(&name).into_iter().flatten() {
                    // Generic code calls the block's own instance. Only its
                    // generic methods have an instance that is not the
                    // definition.
                    let own = *arguments == block.arguments;
                    if arguments.len() == block.arguments.len()
                        && (!own || (!methods.is_empty() && !block.generic_methods.is_empty()))
                    {
                        drops.implementations.push(output.len());
                        register(output.len(), arguments);
                        impl_instance(
                            &source,
                            index,
                            &block,
                            arguments,
                            (methods, !own),
                            (&mut output, &mut register, &mut drops),
                        )?;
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
        if depth == 0
            && matches!(source[index].0, Token::RBrace | Token::Semicolon)
            && let Some(start) = logical.take()
        {
            drops.logical(start..output.len());
        }
        index += 1;
    }
    let (output, written, selections) =
        drops.specialize(output, written, parameters, drop_types, callbacks)?;
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, written, selections))
}

pub(super) fn function_path(source: &[Spanned], start: usize) -> Option<(String, usize)> {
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
    let contract = instance_contract(&source[close + 1..=clauses_end]);
    let parameters_named = parameter_names(source, close + 1, parameters_close);
    let bindings = bind(&contract, &names, &parameters_named, Syntax::Rust);
    Ok(Some((
        name,
        Block {
            end,
            path_start,
            path_end: open,
            contract,
            bindings,
            names,
            parameters_named,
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
    /// A bound impl head and proof-free methods use the same substitution.
    head: ContractPart<'a>,
    /// The type arguments an instance gives: the struct's, the block's
    /// parameters in the struct's order, `T` of `Cell<T>`, or the trait's.
    arguments: Vec<String>,
    /// Each method from `fn` through its proof-free clause block.
    methods: Vec<ContractPart<'a>>,
    /// Each method with type parameters of its own.
    generic_methods: Vec<GenericMethod<'a>>,
}

struct GenericMethod<'a> {
    name: &'a str,
    /// The `fn` token.
    at: usize,
    parameters: usize,
    /// Its signature after its type parameters and its clauses, over the
    /// block's parameters and then its own.
    contract: ContractPart<'a>,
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
    // A type that is not generic can have generic methods.
    let generic = source.get(open).map(|(token, _)| token) == Some(&Token::LessThan);
    let (head, parameters) = if generic {
        let Some(close) = matching(source, open) else {
            return Ok(None);
        };
        let Some(parameters) =
            abstract_parameters(source, open, close, |name| INSTANCE_SCALARS.contains(&name))
        else {
            return Ok(None);
        };
        (close + 1, parameters)
    } else {
        (open, Vec::new())
    };
    // `impl<T> Destruct for path::Node<T>` names the glue's struct after
    // `for`, as a crate trait's implementation names its type.
    let destruct = is_ident(source.get(head), "Destruct") && is_ident(source.get(head + 1), "for");
    let drop = is_ident(source.get(head), "Drop") && is_ident(source.get(head + 1), "for");
    let first = if destruct || drop { head + 2 } else { head };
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
    let inherent = !destruct && !drop && !implements;
    if (arguments.is_empty() && (generic || !inherent))
        || source.get(body_open).map(|(token, _)| token) != Some(&Token::LBrace)
    {
        return Ok(None);
    }
    let position = &source[start].1;
    let unterminated = || error_at(position, "unterminated `impl` block");
    let body_close = matching(source, body_open).ok_or_else(unterminated)?;
    let mut methods = Vec::new();
    let mut generic_methods = Vec::new();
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
        if source.get(at + 2).map(|(token, _)| token) == Some(&Token::LessThan) {
            // A trait's own methods have no type parameters.
            if inherent
                && let Some((Token::Ident(name), _)) = source.get(at + 1)
                && let Some(close) = matching(source, at + 2)
                && let Some(own) = abstract_parameters(source, at + 2, close, |name| {
                    INSTANCE_SCALARS.contains(&name)
                })
            {
                let names = [arguments.as_slice(), &own].concat();
                generic_methods.push(GenericMethod {
                    name,
                    at,
                    parameters: own.len(),
                    contract: ContractPart::new(
                        instance_contract(&source[close + 1..=clauses_end]),
                        &names,
                        Syntax::Rust,
                    ),
                });
            }
        } else if generic {
            methods.push(ContractPart::new(
                instance_contract(&source[at..=clauses_end]),
                &arguments,
                Syntax::Rust,
            ));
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
            head: ContractPart::new(
                Cow::Borrowed(&source[head..body_open]),
                &arguments,
                Syntax::Rust,
            ),
            arguments,
            methods,
            generic_methods,
        },
    )))
}

/// Write the instance block of the `impl` block at `start` at `arguments`:
/// `impl path::Cell<i32> { extern fn ... }`, each method's signature and
/// clauses with each type parameter read as its argument. `methods` holds the
/// instances of its generic methods. The others are written when `plain`.
fn impl_instance(
    source: &[Spanned],
    start: usize,
    block: &ImplBlock<'_>,
    arguments: &[String],
    (methods, plain): (&MethodInstances, bool),
    (tokens, register, drops): (
        &mut Vec<Spanned>,
        &mut impl FnMut(usize, &[String]),
        &mut super::rust_drop_contracts::DropContracts,
    ),
) -> Result<(), ClickError> {
    let position = source[start].1.clone();
    let types = type_arguments(arguments)?;
    tokens.push(source[start].clone());
    block.head.write(&types, tokens);
    tokens.push((Token::LBrace, position.clone()));
    for method in block.methods.iter().filter(|_| plain) {
        let start = tokens.len();
        tokens.push((Token::Ident("extern".into()), method.source[0].1.clone()));
        method.write(&types, tokens);
        if let Some((Token::Ident(name), _)) = method.source.get(1)
            && let Some(target) = methods.get(name).and_then(|calls| calls.get(&[][..]))
        {
            drops.method(target, start..tokens.len());
        }
    }
    for method in &block.generic_methods {
        for (own, target) in methods.get(method.name).into_iter().flatten() {
            if own.len() != method.parameters {
                continue;
            }
            let start = tokens.len();
            let position = &source[method.at].1;
            tokens.push((Token::Ident("extern".into()), position.clone()));
            register(tokens.len(), own);
            tokens.extend_from_slice(&source[method.at..method.at + 2]);
            write_instance_arguments(tokens, own, position);
            let types = [types.as_slice(), &type_arguments(own)?].concat();
            method.contract.write(&types, tokens);
            drops.method(target, start..tokens.len());
        }
    }
    tokens.push((Token::RBrace, position));
    Ok(())
}

/// The `<i32, u8>` after a written instance's name.
fn write_instance_arguments(
    tokens: &mut Vec<Spanned>,
    arguments: &[String],
    position: &SourcePosition,
) {
    tokens.push((Token::LessThan, position.clone()));
    for (at, argument) in arguments.iter().enumerate() {
        if at > 0 {
            tokens.push((Token::Comma, position.clone()));
        }
        tokens.push((Token::Ident(argument.clone()), position.clone()));
    }
    tokens.push((Token::GreaterThan, position.clone()));
}

pub(super) fn type_arguments(arguments: &[String]) -> Result<Vec<Vec<Token>>, ClickError> {
    arguments
        .iter()
        .map(|arg| ContractType::rust(arg).tokens())
        .collect()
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
    parameters: Option<&[String]>,
) -> Result<Vec<Spanned>, ClickError> {
    let position = source[start].1.clone();
    // A block names its declaration's parameters, which an instance may
    // name otherwise; a count that differs is the signature check's.
    let renaming = block
        .parameters_named
        .iter()
        .zip(
            parameters
                .filter(|names| names.len() == block.parameters_named.len())
                .unwrap_or_default(),
        )
        .map(|(generic, instance)| {
            generic
                .as_ref()
                .is_some_and(|generic| generic != instance)
                .then(|| Token::Ident(instance.clone()))
                .into_iter()
                .collect()
        })
        .collect::<Vec<_>>();
    // The instance has no body of its own: its contract is an `extern fn`'s.
    let mut tokens = vec![
        (Token::Ident("extern".into()), position.clone()),
        source[start].clone(),
    ];
    tokens.extend(source[block.path_start..block.path_end].iter().cloned());
    write_instance_arguments(&mut tokens, arguments, &position);
    write_specialized_contract(&mut tokens, block, arguments, &renaming, parameters)?;
    Ok(tokens)
}

/// Specialize a proof-free contract by slot. Neither a substituted type
/// nor an entry expression can introduce another binding or query.
fn write_specialized_contract(
    tokens: &mut Vec<Spanned>,
    block: &Block<'_>,
    arguments: &[String],
    values: &[Vec<Token>],
    parameters: Option<&[String]>,
) -> Result<(), ClickError> {
    let types = type_arguments(arguments)?;
    let reserved = values
        .iter()
        .filter_map(|value| match &value[..] {
            [Token::Ident(name)] => Some(name),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    let mut names = None;
    for ((token, position), binding) in block.contract.iter().zip(&block.bindings) {
        crate::instrumentation::record_deterministic_work(1);
        let value = match binding {
            Binding::Type(slot) => {
                crate::instrumentation::record_deterministic_work(types[*slot].len());
                tokens.extend(
                    types[*slot]
                        .iter()
                        .cloned()
                        .map(|token| (token, position.clone())),
                );
                continue;
            }
            Binding::Value(slot) => {
                if let Some(value) = values.get(*slot).filter(|v| !v.is_empty()) {
                    crate::instrumentation::record_deterministic_work(value.len());
                    tokens.extend(value.iter().cloned().map(|v| (v, position.clone())));
                    continue;
                }
                token
            }
            Binding::Local if matches!(token, Token::Ident(word) if reserved.contains(word)) => {
                let Token::Ident(word) = token else {
                    unreachable!()
                };
                return Err(error_at(
                    position,
                    format!(
                        "the instance names a parameter `{word}`, which the generic function's contract already uses; rename that parameter in the contract"
                    ),
                ));
            }
            Binding::Literal
                if let (Token::RustLoanInput(input), Some(parameters)) = (token, parameters) =>
            {
                let rebound = BoundInput {
                    parameters: Arc::clone(names.get_or_insert_with(|| Arc::from(parameters))),
                    ..(**input).clone()
                };
                tokens.push((Token::RustLoanInput(Arc::new(rebound)), position.clone()));
                continue;
            }
            Binding::Literal | Binding::Local => token,
        };
        tokens.push((value.clone(), position.clone()));
    }
    Ok(())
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
                    Some(parameters.iter().map(|p| p.to_string()).collect()),
                );
        }
        let (tokens, positions) = rust_drop_contracts::qualify_calls(tokens, positions);
        let (tokens, _, _, _) = expand_generic_functions(
            tokens,
            positions,
            &map,
            &BTreeMap::new(),
            &mut Default::default(),
            Default::default(),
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
    fn a_collection_names_its_selected_operation_without_copying_the_contract() {
        let owner = crate::languages::rust::names::path_name(&["items", "State"]);
        let written = expand(
            "fn Vec::drop<T>(v: Vec<T>) {
                consumes Vec<T>(v); requires forall (i: usize) { i < vec::len(v) implies Destruct::ready<T>(vec::get(v, i)) };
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
        assert_eq!(contract.matches("get").count(), 1, "{contract}");
        assert!(
            !contract.contains("Pending") && !contract.contains("Ready"),
            "{contract}"
        );
        assert!(contract.contains(&owner), "{contract}");
        assert!(!contract.contains("step_until"), "{contract}");
        assert!(written.contains("step_until"), "{written}");
        assert!(!contract.contains("self"), "{contract}");
    }

    #[test]
    fn nested_cleanup_uses_the_interfaces_bound_and_projection() {
        use crate::languages::rust::names::{indexed_path, path_name};
        let flag = path_name(&["items", "Flag"]);
        let row = indexed_path(&["Vec"]).unwrap().instance(&flag);
        let written = expand(
            "fn VecDeque::drop<T>(bag: VecDeque<T>) { consumes VecDeque<T>(bag); requires forall (i: usize) { i < deque::count(bag) implies Destruct::ready<T>(deque::item(bag, i)) }; }
             fn Vec::drop<T>(bag: Vec<T>) { consumes Vec<T>(bag); requires forall (i: usize) { i < vec::len(bag) implies Destruct::ready<T>(vec::get(bag, i)) }; }
             impl Destruct for items::Flag {
                fn drop_glue(self) { requires self != items::Flag::Pending; }
            }",
            &[
                (&["Vec", "drop"], &[&flag], &["row"]),
                (&["VecDeque", "drop"], &[&row], &["element_index0"]),
            ],
        );
        // The Rust adapter keeps the original typed index expressions.
        // Composition takes place once their contracts have been parsed.
        for path in [
            "vec `::` len",
            "vec `::` get",
            "deque `::` count",
            "deque `::` item",
        ] {
            assert_eq!(written.matches(path).count(), 1, "{written}");
        }
        assert!(
            written.contains("item `(` element_index0 `,` i `)`"),
            "{written}"
        );
        assert!(!written.contains("bag"), "{written}");
    }

    #[test]
    fn readiness_selects_one_type_and_preserves_the_value_for_the_parser() {
        for call in ["Destruct::ready(x)", "Destruct::ready<u32, u32>(x)"] {
            let error = try_expand(&format!("fn f(x: u32, y: u32) {{ requires {call}; }}"), &[])
                .unwrap_err();
            assert!(
                error.report().contains("expected Destruct::ready"),
                "{call}: {}",
                error.report()
            );
        }
        let valid = expand(
            "fn f(x: u32) { requires Destruct::ready<u32>(get<Pair<A,B>>(x, x)); }",
            &[],
        );
        assert!(valid.contains("get") && valid.contains("Pair"), "{valid}");
    }

    #[test]
    fn readiness_needs_a_known_type() {
        let missing = try_expand(
            "fn release(x: u32) { requires Destruct::ready<Missing>(x); }",
            &[],
        )
        .unwrap_err();
        assert!(
            missing.report().contains("missing consuming Destruct"),
            "{}",
            missing.report()
        );
    }

    #[test]
    fn a_type_argument_cannot_introduce_a_cleanup_clause() {
        use crate::languages::rust::names::{path_name, push_type_argument};
        let mut owner = path_name(&["values", "drops"]);
        push_type_argument(&mut owner, "u32");
        let written = expand(
            "fn Vec::new<T>() -> Vec<T> { produces Vec<T>(result); }",
            &[(&["Vec", "new"], &[&owner], &[])],
        );
        assert!(written.contains("drops"), "{written}");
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
    fn simultaneous_substitution_preserves_fields_and_quantifiers() {
        let written = expand(
            "fn m::keep<A, B>(A: A, x: B) -> A {
                ensures result == A;
                ensures forall (x: A) { x.A == x.B };
                ensures x == m::x;
            }",
            &[(&["m", "keep"], &["B", "A"], &["first", "second"])],
        );
        let (_, instance) = written.split_once("extern ").unwrap();
        for expected in [
            "first `:` B `,` second `:` A `)` `->` B",
            "ensures result `==` first",
            "forall `(` x `:` B `)` `{` x `.` A `==` x `.` B",
            "ensures second `==` m `::` x",
        ] {
            assert!(
                instance.contains(expected),
                "missing {expected}: {instance}"
            );
        }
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

    #[test]
    fn a_method_instance_binds_its_own_arguments_and_its_receivers() {
        use crate::languages::rust::names;
        let (tokens, positions) = tokenizer::tokenize(
            "impl<A> m::Table<A> {
                fn pick<B>(&self, x: B) -> B { ensures result == x; }
            }",
            None,
        )
        .unwrap();
        let owner = ImplKey::Inherent(names::path_name(&["m", "Table"]));
        let method = BTreeMap::from([(vec![names::option_type_name("Item")], "pick".into())]);
        let methods = BTreeMap::from([("pick".into(), method)]);
        let receiver = vec![names::result_type_name("Key", "u32")];
        let instances = BTreeMap::from([(owner, BTreeMap::from([(receiver, methods)]))]);
        let mut parameters = rust_type_resources::TypeParameters::default();
        let (_, _, written, _) = expand_generic_functions(
            tokens,
            positions,
            &BTreeMap::new(),
            &instances,
            &mut parameters,
            Default::default(),
            &mut InterfaceCallbacks::new(),
        )
        .unwrap();
        assert_eq!(written.len(), 2);
        assert_eq!(
            parameters.declared,
            BTreeSet::from(["Key".into(), "Item".into()])
        );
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
        let arguments = vec!["bool".into(), "i32".into()];
        let instances = BTreeMap::from([(key, BTreeMap::from([(arguments, BTreeMap::new())]))]);
        let (tokens, _, written, _) = expand_generic_functions(
            tokens,
            positions,
            &BTreeMap::new(),
            &instances,
            &mut Default::default(),
            Default::default(),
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
    fn termination_measures_stay_on_the_generic_definition() {
        let written = expand(
            "fn m::read<T>(decreases: u32, x: T) -> u32 {
                requires decreases > 0;
                ensures true by { close(); }
                decreases (decreases, 0);
                ensures result == decreases;
            }",
            &[(&["m", "read"], &["u32"], &["n", "x"])],
        );
        let (generic, instance) = written.split_once("extern fn").unwrap();
        assert!(generic.contains("decreases `(` decreases"), "{generic}");
        assert!(!instance.contains("decreases"), "{instance}");
        assert!(
            instance.ends_with(
                "`{` requires n `>` number `0` `;` ensures true `;` ensures result `==` n `;` `}`"
            ),
            "{instance}"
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
