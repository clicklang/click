//! A Rust program has one set of contract declarations. Resolve paths,
//! trait methods and binder identities in the declaring module. Link the
//! program items once in the entry before selecting operations or writing
//! out any instances. A dependency can refer to an implementation supplied
//! by its user, including a type only the user mentions.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use std::sync::Arc;

#[derive(Default)]
pub(super) struct Contracts(BTreeMap<Arc<str>, Arc<[object_model::Spanned]>>);

impl Contracts {
    pub(super) fn import(&mut self, other: &Self) {
        self.0.extend(other.0.clone());
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn link(&self, parser: &mut Parser) {
        for items in self.0.values() {
            work(items.len());
            for (token, position) in items.iter() {
                parser.tokens.push(token.clone());
                parser.positions.push(position.clone());
            }
        }
    }
}

impl Parser {
    /// Only complete top-level program declarations move. Logical
    /// definitions, imports and their checks stay in this module. An
    /// interface cannot attach a proof to a function.
    pub(super) fn publish_rust_contracts(&mut self, identity: &Arc<str>) -> Result<(), ClickError> {
        let tokens = std::mem::take(&mut self.tokens);
        let positions = std::mem::take(&mut self.positions);
        let mut start = 0;
        let mut depth = 0usize;
        let mut items = Vec::new();
        work(tokens.len());
        for (at, token) in tokens.iter().enumerate() {
            match token {
                Token::LBrace | Token::LBracket | Token::LParen => depth += 1,
                Token::RBrace | Token::RBracket | Token::RParen => depth = depth.saturating_sub(1),
                _ => {}
            }
            if depth != 0 || !matches!(token, Token::RBrace | Token::Semicolon) {
                continue;
            }
            let item = &tokens[start..=at];
            let program = matches!(item, [Token::Ident(kind), ..] if kind == "fn" || kind == "impl")
                || matches!(item, [Token::Ident(ext), Token::Ident(kind), ..] if ext == "extern" && kind == "fn");
            if program {
                if matches!(tokens.get(at + 1), Some(Token::Ident(word)) if word == "by") {
                    return Err(rust_trait_objects::error_at(
                        &positions[at + 1],
                        "external function contracts cannot carry proof or decreases clauses",
                    ));
                }
                items.extend(
                    item.iter()
                        .cloned()
                        .zip(positions[start..=at].iter().cloned()),
                );
            } else {
                self.tokens.extend_from_slice(item);
                self.positions.extend_from_slice(&positions[start..=at]);
            }
            start = at + 1;
        }
        self.tokens.extend_from_slice(&tokens[start..]);
        self.positions.extend_from_slice(&positions[start..]);
        if !items.is_empty() {
            self.object_models
                .rust_contracts
                .0
                .insert(identity.clone(), items.into());
        }
        Ok(())
    }
}

impl ObjectModels {
    /// Each emitted instance keeps the source location of its generic
    /// head. Attribute it to the same interface, even after specialization.
    pub(in crate::surface) fn assign_program_owners(&self, file: &mut ClickFile) {
        if self.rust_contracts.is_empty() {
            return;
        }
        for block in &file.function_blocks {
            work(1);
            if let Some(origin) = block.body.name.as_ref().and_then(|p| p.origin.as_ref())
                && let Some((identity, _)) = self.rust_contracts.0.get_key_value(&origin.filename)
                && Arc::ptr_eq(identity, &origin.filename)
            {
                file.declaration_owners.insert(
                    DeclarationIdentity::ProgramFunction(block.signature().name().into()),
                    identity.to_string(),
                );
            }
        }
    }
}
