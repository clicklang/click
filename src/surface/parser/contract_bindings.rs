//! Resolve type and value references in a contract at its declaration.
//! Each slot belongs to one binder. A specialization only visits these
//! slots, never the names or syntax introduced by other arguments.

use super::Token;
use super::rust_trait_objects::{Spanned, is_ident};
use std::borrow::Cow;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(super) enum Syntax {
    /// Click and C resource bodies, including a C callback declarator.
    Resource {
        callback_end: Option<usize>,
    },
    Rust,
    Cpp,
}

/// A contract has separate namespaces for types and values. A path
/// segment, field or bound variable is never an instance argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Binding {
    Literal,
    Type(usize),
    Value(usize),
    Local,
}

/// A fragment with type slots and no value renaming (a class, impl or trait).
pub(super) struct ContractPart<'a> {
    pub(super) source: Cow<'a, [Spanned]>,
    bindings: Vec<Binding>,
}

impl<'a> ContractPart<'a> {
    pub(super) fn new(source: Cow<'a, [Spanned]>, names: &[String], syntax: Syntax) -> Self {
        let bindings = bind(&source, names, &[], syntax);
        Self { source, bindings }
    }

    pub(super) fn write(&self, types: &[Vec<Token>], out: &mut Vec<Spanned>) {
        for (part, binding) in self.source.iter().zip(&self.bindings) {
            if let Binding::Type(slot) = binding {
                out.extend(types[*slot].iter().cloned().map(|t| (t, part.1.clone())));
            } else {
                out.push(part.clone());
            }
        }
    }
}

pub(super) fn bind(
    source: &[Spanned],
    types: &[String],
    parameters: &[Option<String>],
    syntax: Syntax,
) -> Vec<Binding> {
    bind_with_locals(source, types, parameters, syntax, |_| Binding::Local)
}

/// A projected contract can introduce terms, including free names, into
/// the scope of a quantifier or match. Give the caller the local references
/// resolved by the same scope walk so it can freshen them together.
pub(super) fn bind_with_locals<'a>(
    source: &'a [Spanned],
    types: &[String],
    parameters: &[Option<String>],
    syntax: Syntax,
    mut local: impl FnMut(&'a str) -> Binding,
) -> Vec<Binding> {
    crate::instrumentation::record_deterministic_work(
        types.len() + parameters.len() + source.len(),
    );
    let types = types
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    let values = parameters
        .iter()
        .enumerate()
        .filter_map(|(i, name)| Some((name.as_deref()?, i)))
        .collect::<BTreeMap<_, _>>();
    let mut shadowed = BTreeMap::<&str, usize>::new();
    let mut locals = Vec::<(usize, &str)>::new();
    let groups = Groups::read(source);
    let positions = groups.type_positions(source, syntax);
    let mut bindings = vec![Binding::Literal; source.len()];
    let mut binder = None;
    for (at, (token, _)) in source.iter().enumerate() {
        while locals.last().is_some_and(|(end, _)| *end <= at) {
            let (_, name) = locals.pop().unwrap();
            *shadowed.get_mut(name).expect("bound name") -= 1;
        }
        if !values.is_empty()
            && *token == Token::LParen
            && let Some(bounds) = groups.binder(source, at)
        {
            binder = Some(bounds);
        }
        let Token::Ident(name) = token else { continue };
        let name = name.as_str();
        let next = source.get(at + 1).map(|t| &t.0);
        if at > 0 && matches!(source[at - 1].0, Token::Dot | Token::ColonColon)
            || (at > 0 && matches!(syntax, Syntax::Cpp) && source[at - 1].0 == Token::Arrow)
            || (next == Some(&Token::ColonColon) && !matches!(syntax, Syntax::Cpp))
        {
            continue;
        }
        if let Some((close, end, pattern)) = binder
            && at < close
            && (pattern || next == Some(&Token::Colon))
        {
            locals.push((end, name));
            *shadowed.entry(name).or_default() += 1;
        }
        bindings[at] = if positions[at]
            && let Some(&slot) = types.get(name)
        {
            Binding::Type(slot)
        } else if !positions[at] || matches!(syntax, Syntax::Cpp) {
            if shadowed.get(name).copied().unwrap_or(0) > 0 {
                local(name)
            } else if let Some(&slot) = values.get(name) {
                Binding::Value(slot)
            } else {
                Binding::Local
            }
        } else {
            Binding::Local
        };
    }
    bindings
}

/// A list open at some point of a contract.
struct List {
    end: usize,
    types: bool,
    /// Whether it gives fields their values, `Point { x: n }`.
    values: bool,
}

/// Whether `token` starts a clause that can name what it states, as
/// `ensures h: n == 0` does.
fn takes_label(token: &Token) -> bool {
    matches!(token, Token::Ident(word) if matches!(
        word.as_str(),
        "requires" | "ensures" | "owns" | "views" | "consumes" | "produces"
    ))
}

/// Pair delimiters once. A comparison without a closing angle cannot
/// start a list of type arguments. An arm can skip a nested match in one
/// step, so finding all the pattern scopes visits each level only once.
struct Groups(Vec<Option<usize>>);

impl Groups {
    fn read(source: &[Spanned]) -> Self {
        let mut closes = vec![None; source.len()];
        let mut groups = Vec::new();
        let mut angles = Vec::new();
        for (at, (token, _)) in source.iter().enumerate() {
            let floor = groups.last().map_or(0, |&(_, depth)| depth);
            if *token == Token::Semicolon || token.ends_type_argument_list() {
                angles.truncate(floor);
            }
            match token {
                Token::LParen | Token::LBrace | Token::LBracket => groups.push((at, angles.len())),
                Token::RParen | Token::RBrace | Token::RBracket => {
                    if let Some((start, depth)) = groups.pop() {
                        closes[start] = Some(at);
                        angles.truncate(depth);
                    }
                }
                Token::LessThan
                    if at > 0
                        && matches!(source[at - 1].0, Token::Ident(_) | Token::ColonColon) =>
                {
                    angles.push(at)
                }
                Token::GreaterThan | Token::ShiftRight => {
                    // `x < n >> 1` opens no list, so its `>>` is a shift.
                    let count = if *token == Token::ShiftRight { 2 } else { 1 };
                    if angles.len() >= floor + count {
                        for open in angles.drain(angles.len() - count..) {
                            closes[open] = Some(at);
                        }
                    }
                }
                _ => {}
            }
        }
        Self(closes)
    }

    /// Return the parameter list's end, its scope's end and whether the
    /// names are positional pattern bindings or typed quantifier bindings.
    fn binder(&self, source: &[Spanned], open: usize) -> Option<(usize, usize, bool)> {
        let close = self.0[open]?;
        match source.get(close + 1)?.0 {
            Token::LBrace
                if open > 0
                    && (is_ident(source.get(open - 1), "forall")
                        || is_ident(source.get(open - 1), "exists")) =>
            {
                Some((close, self.0[close + 1]?, false))
            }
            Token::FatArrow => {
                let mut end = close + 2;
                while end < source.len() && !matches!(source[end].0, Token::Comma | Token::RBrace) {
                    crate::instrumentation::record_deterministic_work(1);
                    end = self.0[end].unwrap_or(end) + 1;
                }
                Some((close, end, true))
            }
            _ => None,
        }
    }

    /// Propagate type context into tuple, function and application
    /// arguments. In particular the comma in f(x,T,y) introduces a value,
    /// while the same comma in Pair<U,T> introduces a type.
    fn type_positions(&self, source: &[Spanned], syntax: Syntax) -> Vec<bool> {
        let mut out = vec![false; source.len()];
        let mut lists = Vec::<List>::new();
        let mut ty = false;
        // Whether the previous token closed a list of types.
        let mut closed_types = false;
        for (at, (token, _)) in source.iter().enumerate() {
            let after_types = closed_types;
            closed_types = false;
            while let Some(list) = lists.pop_if(|list| list.end <= at) {
                closed_types = list.types;
            }
            if let Some(end) = self.0[at] {
                let meta = at > 0
                    && matches!(&source[at-1].0, Token::Ident(word)
                    if matches!(word.as_str(), "alignof" | "sizeof" | "fn"));
                let callback =
                    matches!(syntax, Syntax::Resource { callback_end: Some(limit) } if at < limit);
                ty = match token {
                    Token::LessThan => true,
                    Token::LParen => ty || meta || callback,
                    Token::LBracket => ty,
                    _ => false,
                };
                let values = *token == Token::LBrace
                    && matches!(
                        source.get(at + 1..at + 3),
                        Some([(Token::Ident(_), _), (Token::Colon, _)])
                    );
                lists.push(List {
                    end,
                    types: ty,
                    values,
                });
                continue;
            }
            ty = match token {
                Token::Ident(name) => {
                    let resource = matches!(syntax, Syntax::Rust)
                        && matches!(source.get(at + 1), Some((Token::LParen, _)))
                        && (at == 0 || !is_ident(source.get(at - 1), "fn"));
                    out[at] = ty || resource || matches!(syntax, Syntax::Cpp);
                    name == "as" || (ty && matches!(name.as_str(), "mut" | "const" | "fn"))
                }
                Token::Amp | Token::Star | Token::Lifetime(_) => ty,
                // In `Point { x: n }` and `ensures h: n == 0` the colon
                // introduces a value.
                Token::Colon => {
                    !lists.last().is_some_and(|list| list.values)
                        && !(at >= 2 && takes_label(&source[at - 2].0))
                }
                // `p->x` reads a field. A result type follows a list of
                // types, a lambda's `|` or a Rust or C++ signature.
                Token::Arrow => match at.checked_sub(1).map(|before| &source[before].0) {
                    Some(Token::RParen) => {
                        after_types || !matches!(syntax, Syntax::Resource { .. })
                    }
                    Some(Token::Pipe) => true,
                    _ => after_types,
                },
                Token::Comma => lists.last().is_some_and(|list| list.types),
                _ => false,
            };
        }
        out
    }
}

/// An operation takes a single expression. A comma inside a nested
/// invocation, type argument list or match belongs to that expression.
pub(super) fn single_argument(source: &[Spanned]) -> bool {
    if source.is_empty() {
        return false;
    }
    let groups = Groups::read(source);
    let mut at = 0;
    while at < source.len() {
        if matches!(source[at].0, Token::Comma | Token::Semicolon) {
            return false;
        }
        at = groups.0[at].unwrap_or(at) + 1;
    }
    true
}

pub(super) fn rust_type_positions(source: &[Spanned]) -> Vec<bool> {
    Groups::read(source).type_positions(source, Syntax::Rust)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/contract_bindings/tests.rs");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::parser::tokenizer;

    fn references(source: &str, syntax: Syntax) -> Vec<Binding> {
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let bound = bind(&source, &["T".into()], &[Some("x".into())], syntax);
        source
            .iter()
            .zip(bound)
            .filter_map(|((token, _), slot)| {
                matches!(token, Token::Ident(name) if name == "x" || name == "T").then_some(slot)
            })
            .collect()
    }

    #[test]
    fn member_and_binder_names_are_local_to_their_scope() {
        use Binding::*;
        assert_eq!(
            references(
                "(x: T) -> T { ensures forall (x: T) { x.T == x.x }; ensures x == m::x; }",
                Syntax::Rust
            ),
            [
                Value(0),
                Type(0),
                Type(0),
                Local,
                Type(0),
                Local,
                Literal,
                Local,
                Literal,
                Value(0),
                Literal
            ],
        );
        assert_eq!(
            references(
                "T Cell<T>::get(T x) { ensures result == x->T + x.x; }",
                Syntax::Cpp
            ),
            [
                Type(0),
                Type(0),
                Type(0),
                Value(0),
                Value(0),
                Literal,
                Value(0),
                Literal
            ],
        );
        assert_eq!(
            references(
                "(T: T*) { field T: Option<T>; owns *T; }",
                Syntax::Resource { callback_end: None }
            ),
            [Local, Type(0), Local, Type(0), Local],
        );
    }

    #[test]
    fn patterns_shadow_only_their_arm_including_nested_matches() {
        use Binding::*;
        assert_eq!(
            references(
                "match x { Option::Some(x) => f(x, match x {
                    Option::Some(x) => x, Option::None => x,
                }, x), Option::None => x } == x",
                Syntax::Rust,
            ),
            [
                Value(0),
                Local,
                Local,
                Local,
                Local,
                Local,
                Local,
                Local,
                Value(0),
                Value(0)
            ]
        );
    }

    #[test]
    fn a_field_is_not_the_type_parameter_of_its_name() {
        use Binding::*;
        let resource = Syntax::Resource { callback_end: None };
        assert_eq!(
            references(
                "(p: struct T*) { field f: (T, T) -> T; fact p->T == q[0]->T; fact (p)->T == p.T; }",
                resource
            ),
            [
                Local,
                Type(0),
                Type(0),
                Type(0),
                Local,
                Local,
                Local,
                Literal
            ],
        );
        assert_eq!(
            references("fact g(|y: T, z: T| -> T { p->T });", resource),
            [Type(0), Type(0), Type(0), Local],
        );
    }

    #[test]
    fn a_shift_does_not_close_a_type_list() {
        use Binding::*;
        for syntax in [Syntax::Resource { callback_end: None }, Syntax::Rust] {
            assert_eq!(
                references("requires i < x >> 1; ensures not (i < T >> 1);", syntax),
                [Value(0), Local]
            );
            assert_eq!(
                references("owns r<Pair<U, T>>(x); requires i < x >> 1;", syntax),
                [Type(0), Value(0), Value(0)]
            );
        }
    }

    #[test]
    fn a_colon_can_introduce_a_value() {
        use Binding::*;
        assert_eq!(
            references(
                "(x: T) -> T { requires h: x == 0; ensures g: T == x; \
                 ensures result == Point { x: x, T: x, y: x as T }; }",
                Syntax::Rust
            ),
            [
                Value(0),
                Type(0),
                Type(0),
                Value(0),
                Local,
                Value(0),
                Value(0),
                Value(0),
                Local,
                Value(0),
                Value(0),
                Type(0)
            ],
        );
    }

    #[test]
    fn term_arguments_do_not_inherit_type_context() {
        use Binding::*;
        for syntax in [Syntax::Resource { callback_end: None }, Syntax::Rust] {
            assert_eq!(
                references("x < T and T > x", syntax),
                [Value(0), Local, Local, Value(0)]
            );
            assert_eq!(
                references(
                    "(x: (T, Option<T>, T)) -> Pair<T, T> { ensures f(x, T, T) == x[T]; }",
                    syntax,
                ),
                [
                    Value(0),
                    Type(0),
                    Type(0),
                    Type(0),
                    Type(0),
                    Type(0),
                    Value(0),
                    Local,
                    Local,
                    Value(0),
                    Local
                ]
            );
        }
    }
}
