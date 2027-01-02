//! Bind the public loan before the compiler import is lowered. The same
//! reader consumes the clause in its resolved module, so a prepared import
//! cannot silently supply the contract of a different sidecar.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::{
    LoanCall, LoanComponent, LoanDeclarations, LoanOpening, LoanOperator, LoanResult, LoanTarget,
};
use std::ops::Range;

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
            if !module.source().contains("fn") || (!interface && !module.source().contains("loan"))
            {
                continue;
            }
            let container =
                crate::source::SourceContainer::new(module.identity(), module.line_offset());
            let (mut tokens, positions) = tokenizer::tokenize(module.source(), Some(&container))?;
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
                    let loans = if source[body + 1..end]
                        .iter()
                        .any(|t| is_ident(Some(t), "loan"))
                    {
                        let parameters = parameter_names(&source, open, close)
                            .into_iter()
                            .collect::<Option<Vec<_>>>()
                            .ok_or_else(|| {
                                error_at(position, "name the parameters of a returned loan")
                            })?;
                        read(&source, body, end, &parameters)?.0
                    } else {
                        None
                    };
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

type Openings = (Option<LoanResult<LoanOpening>>, Vec<Range<usize>>);

/// A named component has one outgoing edge, either to a result field
/// or through a child opening. Resolve the names in the contract only.
/// Only the correspondence between components and fields is exported.
#[derive(Default)]
struct Bindings {
    result: Option<LoanResult<LoanOpening>>,
    fields: Vec<LoanOpening>,
    products: Vec<(LoanCall, Vec<String>)>,
    components: BTreeMap<String, Option<LoanComponent<LoanCall>>>,
}

impl Bindings {
    fn finish(mut self) -> Result<Option<LoanResult<LoanOpening>>, String> {
        for (call, names) in self.products {
            let parts = names
                .into_iter()
                .map(|name| {
                    self.components
                        .remove(&name)
                        .flatten()
                        .ok_or_else(|| format!("missing returned loan for component `{name}`"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            self.fields.push(LoanOpening {
                call,
                target: LoanTarget::Product(parts),
            });
        }
        if self.fields.is_empty() {
            return Ok(self.result);
        }
        if self.result.is_some() {
            return Err("a returned loan must describe the whole result or its fields".into());
        }
        Ok(Some(LoanResult::Fields(self.fields)))
    }
}

pub(super) fn read(
    source: &[Spanned],
    body: usize,
    end: usize,
    parameters: &[String],
) -> Result<Openings, ClickError> {
    let mut spans = Vec::new();
    let mut loans = Bindings::default();
    let names = parameters
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    let mut at = body + 1;
    while at < end {
        work(1);
        match &source[at].0 {
            Token::Ident(kind)
                if kind == "loan"
                    && (at == body + 1
                        || matches!(source[at - 1].0, Token::Semicolon | Token::RBrace)) =>
            {
                let mut reader = Reader {
                    tokens: &source[at + 1..end],
                    parameters: &names,
                };
                reader
                    .opening(&mut loans)
                    .map_err(|msg| error_at(&source[at].1, msg))?;
                let next = end - reader.tokens.len();
                spans.push(at..next);
                at = next;
            }
            Token::LBrace | Token::LParen | Token::LBracket => {
                at = matching(source, at)
                    .ok_or_else(|| error_at(&source[at].1, "unterminated loan contract"))?
                    + 1;
            }
            _ => at += 1,
        }
    }
    Ok((
        loans
            .finish()
            .map_err(|msg| error_at(&source[body].1, msg))?,
        spans,
    ))
}

struct Reader<'a> {
    tokens: &'a [Spanned],
    parameters: &'a BTreeMap<&'a str, usize>,
}

impl Reader<'_> {
    fn consume(&mut self, token: Token) -> bool {
        if self.tokens.first().is_some_and(|(t, _)| *t == token) {
            self.tokens = &self.tokens[1..];
            return true;
        }
        false
    }

    fn expect(&mut self, token: Token) -> Result<(), String> {
        if self.consume(token.clone()) {
            Ok(())
        } else {
            Err(format!("expected {token} in returned loan"))
        }
    }

    fn path(&mut self) -> Result<String, String> {
        let mut path = String::new();
        loop {
            let Some((Token::Ident(segment), _)) = self.tokens.first() else {
                return Err("expected a parameter or library operation in returned loan".into());
            };
            path.push_str(segment);
            self.tokens = &self.tokens[1..];
            if !self.consume(Token::ColonColon) {
                return Ok(path);
            }
            path.push_str("::");
        }
    }

    fn opening(&mut self, bindings: &mut Bindings) -> Result<(), String> {
        if self.consume(Token::LParen) {
            let mut names = Vec::new();
            loop {
                let name = self.path()?;
                if name == "result"
                    || name.contains("::")
                    || self.parameters.contains_key(name.as_str())
                    || bindings.components.insert(name.clone(), None).is_some()
                {
                    return Err(format!(
                        "expected a fresh loan component name, found `{name}`"
                    ));
                }
                names.push(name);
                if !self.consume(Token::Comma) {
                    break;
                }
            }
            self.expect(Token::RParen)?;
            self.expect(Token::Ident("from".into()))?;
            let operation = self.path()?;
            bindings.products.push((self.call(operation)?, names));
        } else {
            self.expect(Token::Ident("result".into()))?;
            if self.consume(Token::Dot) {
                let Some((Token::Number(index), _)) = self.tokens.first() else {
                    return Err("expected a result field number".into());
                };
                self.tokens = &self.tokens[1..];
                self.expect(Token::Ident("from".into()))?;
                self.field(*index as usize, bindings)?;
            } else {
                self.expect(Token::Ident("from".into()))?;
                let result = if self.consume(Token::Ident("if".into())) {
                    let name = self.path()?;
                    let guard = self.parameter(&name)?;
                    self.expect(Token::LBrace)?;
                    let yes = self.whole()?;
                    self.expect(Token::RBrace)?;
                    self.expect(Token::Ident("else".into()))?;
                    self.expect(Token::LBrace)?;
                    let no = self.whole()?;
                    self.expect(Token::RBrace)?;
                    LoanResult::Choice {
                        guard,
                        arms: [yes, no],
                    }
                } else {
                    LoanResult::Whole(self.whole()?)
                };
                if bindings.result.replace(result).is_some() {
                    return Err("duplicate whole-result loan".into());
                }
            }
        }
        self.expect(Token::Semicolon)
    }

    fn whole(&mut self) -> Result<LoanOpening, String> {
        let operation = self.path()?;
        Ok(LoanOpening {
            target: LoanTarget::Result,
            call: self.call(operation)?,
        })
    }

    fn field(&mut self, field: usize, bindings: &mut Bindings) -> Result<(), String> {
        let operation = self.path()?;
        let (receiver, child) = if self.tokens.first().is_some_and(|t| t.0 == Token::Semicolon) {
            (operation, None)
        } else if let [(Token::LParen, _), (Token::Ident(name), _), ..] = self.tokens
            && bindings.components.contains_key(name)
        {
            self.tokens = &self.tokens[2..];
            let inputs = self.rest(vec![])?;
            (name.clone(), Some(LoanCall { operation, inputs }))
        } else {
            bindings.fields.push(LoanOpening {
                target: LoanTarget::Field(field),
                call: self.call(operation)?,
            });
            return Ok(());
        };
        let component = bindings
            .components
            .get_mut(&receiver)
            .ok_or_else(|| format!("unknown loan component `{receiver}`"))?;
        if component.replace(LoanComponent { field, child }).is_some() {
            return Err(format!("repeated loan component `{receiver}`"));
        }
        Ok(())
    }

    fn call(&mut self, operation: String) -> Result<LoanCall, String> {
        self.expect(Token::LParen)?;
        let first = self.input(0, 0)?;
        let inputs = self.rest(vec![first])?;
        Ok(LoanCall { operation, inputs })
    }

    fn rest(&mut self, mut inputs: Vec<LoanInput>) -> Result<Vec<LoanInput>, String> {
        while self.consume(Token::Comma) {
            inputs.push(self.input(0, 0)?);
        }
        self.expect(Token::RParen)?;
        Ok(inputs)
    }

    fn parameter(&self, name: &str) -> Result<usize, String> {
        self.parameters
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown returned loan parameter `{name}`"))
    }

    /// Only the pure entry expressions supported by the expiry ABI.
    fn input(&mut self, min: usize, depth: usize) -> Result<LoanInput, String> {
        use rust_literals::IntegerSuffix;
        work(1);
        if depth > 64 {
            return Err("returned loan expression nested too deeply".into());
        }
        let mut left = if self.consume(Token::LParen) {
            let value = self.input(0, depth + 1)?;
            self.expect(Token::RParen)?;
            value
        } else if matches!(self.tokens.first(), Some((Token::Ident(_), _))) {
            let path = self.path()?;
            if self.consume(Token::LParen) {
                let observer = LoanObserver::named(&path)
                    .ok_or_else(|| format!("unknown returned loan observer `{path}`"))?;
                let name = self.path()?;
                self.expect(Token::RParen)?;
                LoanInput::Observed {
                    receiver: self.parameter(&name)?,
                    observer,
                }
            } else {
                LoanInput::Parameter(self.parameter(&path)?)
            }
        } else {
            let value = match self.tokens.first().map(|t| &t.0) {
                Some(Token::Number(n)) => Some(u64::from(*n)),
                Some(Token::RustInteger(n))
                    if matches!(
                        n.suffix,
                        None | Some(IntegerSuffix::Usize | IntegerSuffix::U64)
                    ) =>
                {
                    n.digits.parse().ok()
                }
                Some(Token::UnsuffixedUInt64(n)) => Some(*n),
                Some(Token::UnsuffixedInt64(n)) => u64::try_from(*n).ok(),
                _ => None,
            }
            .ok_or("expected a parameter, observer or usize in returned loan")?;
            self.tokens = &self.tokens[1..];
            LoanInput::Usize(value)
        };
        loop {
            let (precedence, operator) = match self.tokens.first().map(|t| &t.0) {
                Some(Token::Plus) => (1, LoanOperator::Add),
                Some(Token::Minus) => (1, LoanOperator::Subtract),
                Some(Token::Star) => (2, LoanOperator::Multiply),
                Some(Token::Slash) => (2, LoanOperator::Divide),
                Some(Token::Percent) => (2, LoanOperator::Remainder),
                _ => break,
            };
            if precedence < min {
                break;
            }
            self.tokens = &self.tokens[1..];
            left = LoanInput::binary(operator, left, self.input(precedence + 1, depth + 1)?)?;
        }
        Ok(left)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn declarations(body: &str) -> Result<LoanDeclarations, ClickError> {
        ClickProject::new("caller.click", [
            ClickModuleSource::new("api.interface.click", format!(
                "fn helper<T>(v: &mut Vec<T>, i: usize, b: bool) -> (&mut T, SliceMut<T>) {{ {body} }}"
            ), []),
            ClickModuleSource::new("caller.click", "verifying \"slots.rs\";", ["api.interface.click".into()]),
        ]).rust_loan_declarations()
    }

    #[test]
    fn bind_each_split_component_once_by_position() {
        let openings = declarations(
            "loan (left, right) from Vec::split_at_mut(v, i);
             loan result.1 from right;
             loan result.0 from SliceMut::index_mut(left, Vec::len(v) - 2usize * i);",
        )
        .unwrap();
        let Some(LoanResult::Fields(fields)) = &openings["helper"] else {
            panic!("fields")
        };
        let LoanTarget::Product(parts) = &fields[0].target else {
            panic!("product")
        };
        assert_eq!(
            parts[1],
            LoanComponent {
                field: 1,
                child: None
            }
        );
        assert_eq!(parts[0].field, 0);
        let child = parts[0].child.as_ref().unwrap();
        assert_eq!(child.operation, "SliceMut::index_mut");
        let [LoanInput::Computed(index)] = &child.inputs[..] else {
            panic!("one index")
        };
        assert_eq!(index.operator, LoanOperator::Subtract);
        assert!(matches!(
            index.left,
            LoanInput::Observed { receiver: 0, .. }
        ));
        let LoanInput::Computed(offset) = &index.right else {
            panic!("offset")
        };
        assert_eq!(offset.operator, LoanOperator::Multiply);
        assert_eq!(offset.left, LoanInput::Usize(2));
        assert_eq!(offset.right, LoanInput::Parameter(1));
    }

    #[test]
    fn a_choice_keeps_the_guard_and_both_entry_indices() {
        let project = ClickProject::new(
            "entry.click",
            [ClickModuleSource::new(
                "entry.click",
                r#"verifying "slots.rs";
                   fn pick<T>(j: usize, left: bool, v: &Vec<T>, i: usize) -> Result<&T, &T> {
                       loan result from if left { Vec::index(v, i) } else { Vec::index(v, j) };
                   }"#,
                [],
            )],
        );
        let loans = project.rust_loan_declarations().unwrap();
        let Some(LoanResult::Choice { guard, arms }) = &loans["pick"] else {
            panic!("expected conditional loan")
        };
        assert_eq!(*guard, 1);
        for (arm, slot) in arms.iter().zip([3, 0]) {
            assert_eq!(
                arm.call.inputs,
                [LoanInput::Parameter(2), LoanInput::Parameter(slot)]
            );
        }
    }

    #[test]
    fn missing_and_ill_scoped_loan_clauses_are_distinct() {
        assert_eq!(declarations("ensures true;").unwrap()["helper"], None);
        for (body, reason) in [
            (
                "loan result from Vec::index(v, j);",
                "unknown returned loan parameter",
            ),
            (
                "loan result from Vec::index(v, guess(v));",
                "unknown returned loan observer",
            ),
            (
                "loan (v, y) from Vec::split_at_mut(v, i);",
                "fresh loan component",
            ),
            (
                "loan (x, y) from Vec::split_at_mut(v, i); loan result.1 from x;",
                "missing returned loan",
            ),
            (
                "loan (x, y) from Vec::split_at_mut(v, i); loan result.1 from x; loan result.0 from x;",
                "repeated loan component",
            ),
            (
                "loan result from Vec::index(v, i); loan result.1 from Vec::index(v, i);",
                "whole result or its fields",
            ),
        ] {
            let error = declarations(body).unwrap_err().report();
            assert!(
                error.contains(reason) && error.contains("api.interface.click"),
                "{error}"
            );
        }
    }
}
