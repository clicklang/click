//! Bind a source operation to an ordinary predicate member while the
//! receiver still has its nominal program type. A logical type alone can
//! conflate distinct owners (for instance a handle and a borrowed pointer).
use super::rust_trait_objects::{Spanned, error_at, matching};
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use std::ops::Range;

mod selections;
pub(super) use selections::{Selection, Selections, Variant};

#[derive(Clone, Copy, Debug)]
pub(super) struct Member<'a> {
    module: &'a str,
    owner: &'a str,
    signature: &'a ClickFunctionDefinition,
}

impl<'a> Member<'a> {
    pub(super) fn library(module: &'a str, name: &'a str) -> Result<Self, ClickError> {
        let file = validation::library_module_declarations(module)?;
        Self::resolve(file, module, name)
    }

    pub(super) fn resolve(
        file: &'a ClickFile,
        module: &'a str,
        name: &'a str,
    ) -> Result<Self, ClickError> {
        let invalid = || {
            ClickError::new(format!(
                "expected a predicate member taking one receiver: `{name}`"
            ))
        };
        let (owner, slot) = name.split_once("::").ok_or_else(invalid)?;
        let bound = file.bounds.declaration(owner).ok_or_else(invalid)?;
        let signature = bound.predicates.get(slot).ok_or_else(invalid)?.source();
        if !matches!(signature.parameters(), [value] if matches!(value.click_type(), ClickType::Parameter(p) if p == &bound.parameter))
        {
            return Err(invalid());
        }
        // Implicit evidence covers the whole bound. A missing operation,
        // parent or proof must never be supplied by the source adapter.
        if !bound.functions.is_empty()
            || !bound.laws.is_empty()
            || !bound.parents.is_empty()
            || bound.predicates.len() != 1
        {
            return Err(ClickError::new(format!(
                "incomplete program instance for bound `{owner}`"
            )));
        }
        Ok(Self {
            module,
            owner,
            signature,
        })
    }

    pub(super) fn register(self, catalog: &mut bounds::Catalog) -> &'a str {
        catalog.program_bounds.insert(self.owner().to_owned());
        self.module
    }

    pub(super) fn owner(self) -> &'a str {
        self.owner
    }

    pub(super) fn name(self) -> &'a str {
        self.signature.name()
    }

    fn matches(self, token: &Token) -> bool {
        matches!(token, Token::Ident(name) if name == self.name())
    }

    pub(super) fn used_in(self, source: &[Spanned]) -> bool {
        source.iter().any(|(token, _)| self.matches(token))
    }

    pub(super) fn applications<'s>(
        self,
        source: &'s [Spanned],
        range: Range<usize>,
        type_at: impl Fn(&[Spanned], &mut usize, &mut usize) -> Option<String> + 's,
    ) -> impl Iterator<Item = Result<Application, ClickError>> + 's
    where
        'a: 's,
    {
        let mut at = range.start;
        let source = &source[..range.end];
        std::iter::from_fn(move || {
            at += source[at..]
                .iter()
                .position(|(token, _)| self.matches(token))?;
            let call = self.application(source, at, &type_at);
            at = call.as_ref().map_or(source.len(), |c| c.end);
            Some(call)
        })
    }

    /// The usual bound qualification pass already resolved the path.
    /// Keep the source type until its operation has been selected. In
    /// particular, do not reconstruct it from the logical representation.
    fn application(
        self,
        source: &[Spanned],
        at: usize,
        type_at: impl FnOnce(&[Spanned], &mut usize, &mut usize) -> Option<String>,
    ) -> Result<Application, ClickError> {
        use Token::*;
        let generics = at + 1;
        let invalid = || error_at(&source[at].1, format!("expected {}<T>(value)", self.name()));
        if !matches!(source.get(generics), Some((LessThan, _))) {
            return Err(invalid());
        }
        let mut open = generics + 1;
        let mut pending = 0;
        let ty = type_at(source, &mut open, &mut pending).ok_or_else(invalid)?;
        if pending == 0 && matches!(source.get(open), Some((GreaterThan, _))) {
            open += 1;
        } else if pending != 1 {
            return Err(invalid());
        }
        if !matches!(source.get(open), Some((LParen, _))) {
            return Err(invalid());
        }
        let close = matching(source, open).ok_or_else(invalid)?;
        let value = &source[open + 1..close];
        if !super::contract_bindings::single_argument(value) {
            return Err(invalid());
        }
        work(close - at);
        Ok(Application {
            start: at,
            ty,
            open,
            end: close + 1,
        })
    }
}

pub(super) struct Application {
    pub(super) start: usize,
    pub(super) ty: String,
    pub(super) open: usize,
    pub(super) end: usize,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_program_binding_supplies_exactly_one_receiver_predicate() {
        for (members, reason) in [
            ("predicate other(x: T);", "expected a predicate member"),
            ("predicate allowed(x: int32);", "taking one receiver"),
            ("predicate allowed(x: T, y: T);", "taking one receiver"),
            (
                "predicate allowed(x: T); predicate other(x: T);",
                "incomplete program instance",
            ),
            (
                "predicate allowed(x: T); law extra() { ensures true; }",
                "incomplete program instance",
            ),
        ] {
            let file = parser::parse(&format!("bound Release<T> {{ {members} }}")).unwrap();
            let error = Member::resolve(&file, "test.click", "Release::allowed").unwrap_err();
            assert!(error.message().contains(reason), "{members}: {error}");
        }
    }
}
