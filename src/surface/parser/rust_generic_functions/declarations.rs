//! Read a returned borrow from the permissions in the contract. This
//! runs before the Rust import (including opaque captures) and again at
//! the boundary to a prepared import. It never consults a proof, a value
//! equality, the names of program functions or their implementations.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::{
    LoanCall, LoanComponent, LoanDeclarations, LoanOpening, LoanOperator, LoanResult, LoanTarget,
    standard_library::{self, LoanProtocol},
};

mod catalog;
mod inputs;
mod products;
use catalog::{CLOSINGS, Role};
use inputs::{Argument, Parameters};
use products::Outputs;

impl ClickProject {
    pub fn rust_loan_declarations(&self) -> Result<LoanDeclarations, ClickError> {
        let mut declarations = BTreeMap::new();
        if !self.modules().iter().any(|module| {
            module
                .verifying_source_paths()
                .is_ok_and(|paths| paths.iter().any(|path| path.ends_with(".rs")))
        }) {
            return Ok(Arc::new(declarations));
        }
        for module in self.modules() {
            let interface = module.identity().ends_with(".interface.click");
            let code = module.source();
            if !code.contains("fn")
                || (!interface && !code.contains("produces") && !code.contains("projects"))
            {
                continue;
            }
            let container =
                crate::source::SourceContainer::new(module.identity(), module.line_offset());
            let (mut tokens, positions) = tokenizer::tokenize(code, Some(&container))?;
            rust_literals::normalize_tokens(&mut tokens);
            let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
            let mut depth = 0usize;
            for (at, (token, position)) in source.iter().enumerate() {
                work(1);
                if depth == 0
                    && is_ident(source.get(at), "fn")
                    && let Some((name, start)) = function_path(&source, at)
                    && let Some((open, close, body)) = header(&source, start)
                    && let Some(end) = matching(&source, body)
                {
                    let loans = read(&source, open, close, body, end)?;
                    if (interface || loans.is_some()) && declarations.insert(name, loans).is_some()
                    {
                        return Err(error_at(position, "duplicate Rust function contract"));
                    }
                }
                match token {
                    Token::LParen | Token::LBrace | Token::LBracket => depth += 1,
                    Token::RParen | Token::RBrace | Token::RBracket => {
                        depth = depth.saturating_sub(1)
                    }
                    _ => {}
                }
            }
        }
        Ok(Arc::new(declarations))
    }
}

pub(super) fn header(source: &[Spanned], mut open: usize) -> Option<(usize, usize, usize)> {
    if matches!(source.get(open), Some((Token::LessThan, _))) {
        open = matching(source, open)? + 1;
    }
    if source.get(open)?.0 != Token::LParen {
        return None;
    }
    let close = matching(source, open)?;
    let body = (close + 1..source.len())
        .find(|&i| matches!(source[i].0, Token::LBrace | Token::Semicolon))?;
    (source[body].0 == Token::LBrace).then_some((open, close, body))
}

/// Top-level parameters or arguments, keeping nested applications intact.
fn separated(source: &[Spanned]) -> Vec<&[Spanned]> {
    let mut parts = Vec::new();
    let mut start = 0;
    let mut depth = 0usize;
    for (at, (token, _)) in source.iter().enumerate() {
        match token {
            Token::LParen | Token::LBracket | Token::LBrace | Token::LessThan => depth += 1,
            Token::RParen | Token::RBracket | Token::RBrace | Token::GreaterThan => {
                depth = depth.saturating_sub(1)
            }
            Token::ShiftRight => depth = depth.saturating_sub(2),
            Token::Comma if depth == 0 => {
                parts.push(&source[start..at]);
                start = at + 1;
            }
            _ => {}
        }
    }
    if start < source.len() {
        parts.push(&source[start..]);
    }
    parts
}

fn identifier(token: &Spanned) -> Option<&str> {
    match &token.0 {
        Token::Ident(name) => Some(name),
        _ => None,
    }
}

/// Leave type arguments to the normal resource elaborator and signature
/// checks. Only the outer application and its data arguments bind an expiry.
struct Resource<'a> {
    name: &'a str,
    args: Vec<&'a [Spanned]>,
    label: Option<&'a str>,
}

impl<'a> Resource<'a> {
    fn read(clause: &'a [Spanned]) -> Option<Self> {
        let name = identifier(clause.get(1)?)?;
        // Type arguments can themselves contain tuples or nested
        // applications ending in a single >> token.
        let mut open = 2;
        if clause.get(open)?.0 == Token::LessThan {
            let mut nested = 1usize;
            open += 1;
            while nested != 0 {
                match clause.get(open)?.0 {
                    Token::LessThan => nested += 1,
                    Token::GreaterThan => nested -= 1,
                    Token::ShiftRight => nested = nested.checked_sub(2)?,
                    _ => {}
                }
                open += 1;
            }
        }
        if clause.get(open)?.0 != Token::LParen {
            return None;
        }
        let close = matching(clause, open)?;
        let label = match &clause[close + 1..] {
            [keyword, label]
                if is_ident(Some(keyword), "from") || is_ident(Some(keyword), "as") =>
            {
                Some(identifier(label)?)
            }
            _ => None,
        };
        Some(Self {
            name,
            args: separated(&clause[open + 1..close]),
            label,
        })
    }
}

pub(super) fn read(
    source: &[Spanned],
    open: usize,
    close: usize,
    body: usize,
    end: usize,
) -> Result<Option<LoanResult<LoanOpening>>, ClickError> {
    let block = &source[body + 1..end];
    if !block
        .iter()
        .any(|t| is_ident(Some(t), "produces") || is_ident(Some(t), "projects"))
    {
        return Ok(None);
    }
    // A proof attached to one output never supplies another output.
    // Interfaces without proofs already have ordinary clause boundaries.
    let clauses = if block.iter().any(|t| is_ident(Some(t), "by")) {
        let contract = instance_contract(&source[body..=end]);
        split_clauses(&contract[1..contract.len() - 1])
    } else {
        split_clauses(block)
    };
    let params = Parameters::new(&source[open + 1..close], &clauses);
    let mut outputs = Outputs::default();
    for clause in &clauses {
        work(1);
        let projected = is_ident(clause.first(), "projects");
        if !(projected || is_ident(clause.first(), "produces")) {
            continue;
        }
        let Some(resource) = Resource::read(clause) else {
            continue;
        };
        let Some(pattern) = CLOSINGS.resources.get(resource.name) else {
            continue;
        };
        let p = &clause[0].1;
        if projected && resource.label.is_none() {
            return Err(error_at(
                p,
                "a returned projection must name its input view with `from`",
            ));
        }
        let output = params
            .bind(&resource, pattern)
            .map_err(|msg| error_at(p, msg))?;
        outputs
            .add(output, pattern)
            .map_err(|msg| error_at(p, msg))?;
    }
    outputs
        .finish()
        .map_err(|msg| error_at(&source[body].1, msg))
}

#[cfg(test)]
mod tests;
