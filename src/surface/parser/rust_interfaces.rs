//! A Rust program has one set of contract declarations. Resolve paths,
//! trait methods and binder identities in the declaring module. Link the
//! program items once in the entry before selecting operations or writing
//! out any instances. A dependency can refer to an implementation supplied
//! by its user, including a type only the user mentions.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use std::sync::Arc;

struct Item {
    function: Option<String>,
    source: Vec<object_model::Spanned>,
}

#[derive(Default)]
pub(super) struct Contracts(BTreeMap<Arc<str>, Arc<[Item]>>);

impl Contracts {
    pub(super) fn import(&mut self, other: &Self) {
        self.0.extend(other.0.clone());
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub(super) fn link(
        &self,
        parser: &mut Parser,
        instances: &BTreeMap<String, rust_generic_functions::Instances>,
    ) {
        // The importer can omit a helper reached only through another
        // opaque helper. A prepared program indexes every signature
        // (including opaque ones) in locals_by_function. Link against
        // that index, keeping the templates of any concrete instances.
        // Impl blocks provide operations selected by type, independently
        // of whether there is an explicit call to the method.
        for item in self.0.values().flat_map(|items| items.iter()) {
            work(1);
            if let Some(name) = &item.function
                && !parser.locals_by_function.is_empty()
                && !parser.locals_by_function.contains_key(name)
                && !instances.contains_key(name)
            {
                continue;
            }
            work(item.source.len());
            for (token, position) in &item.source {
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
            let locations = &positions[start..=at];
            start = at + 1;
            let head = match item {
                [Token::Ident(kind), ..] if kind == "impl" => None,
                [Token::Ident(kind), ..] if kind == "fn" => Some(0),
                [Token::Ident(ext), Token::Ident(kind), ..] if ext == "extern" && kind == "fn" => {
                    Some(1)
                }
                _ => {
                    self.tokens.extend_from_slice(item);
                    self.positions.extend_from_slice(locations);
                    continue;
                }
            };
            if matches!(tokens.get(start), Some(Token::Ident(word)) if word == "by") {
                return Err(rust_trait_objects::error_at(
                    &positions[start],
                    "external function contracts cannot carry proof or decreases clauses",
                ));
            }
            let source = item
                .iter()
                .cloned()
                .zip(locations.iter().cloned())
                .collect::<Vec<_>>();
            let function = head
                .and_then(|i| rust_generic_functions::function_path(&source, i))
                .map(|(name, _)| name);
            items.push(Item { function, source });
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
