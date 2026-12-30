//! Types in generic contracts, before a concrete signature or layout is needed.
//! Keep the frontend's resolved leaves, including qualified paths, intact.
//! Only a leaf in the enclosing declaration's scope can become a slot.
use super::rust_trait_objects::error_at;
use super::*;
use crate::languages::rust::names;
use std::rc::Rc;

#[derive(Clone)]
pub(super) enum Constructor {
    Named(String),
    /// The importer identifies some target scalars inside library values.
    Library(&'static str),
    Tuple,
    Function,
}

#[derive(Clone)]
pub(super) enum ContractType {
    Atom(Rc<str>),
    Application(Rc<Constructor>, Rc<[Self]>),
}

impl ContractType {
    pub(super) fn atom(name: impl Into<Rc<str>>) -> Self {
        Self::Atom(name.into())
    }

    fn application(head: Constructor, children: impl Iterator<Item = Self>) -> Self {
        Self::Application(Rc::new(head), children.collect())
    }

    /// The type grammar is shared. A source adapter supplies the identity
    /// of a program leaf, e.g. C++ keeps Clang's distinct integer ranks.
    pub(super) fn click(ty: &ClickType, leaf: fn(&ClickType) -> String) -> Self {
        let child = |ty: &ClickType| Self::click(ty, leaf);
        match ty {
            ClickType::Algebraic(app) if crate::surface::tuples::arity(&app.name).is_some() => {
                Self::application(Constructor::Tuple, app.arguments.iter().map(child))
            }
            ClickType::Algebraic(app) if !app.arguments.is_empty() => Self::application(
                Constructor::Named(app.name.clone()),
                app.arguments.iter().map(child),
            ),
            ClickType::Function { parameters, result } => Self::application(
                Constructor::Function,
                parameters.iter().chain([result.as_ref()]).map(child),
            ),
            _ => Self::atom(leaf(ty)),
        }
    }

    pub(super) fn rust(ty: &str) -> Self {
        let (base, arguments) = rust_type_resources::split_type(ty);
        if arguments.is_empty() {
            return Self::atom(names::display_rust_names(ty).as_ref());
        }
        let head = names::library_type_base(&base)
            .map(Constructor::Library)
            .unwrap_or_else(|| Constructor::Named(names::display_rust_names(&base).into_owned()));
        Self::application(head, arguments.iter().map(|ty| Self::rust(ty)))
    }

    /// Bind once at the declaration, recording the edges needed by the
    /// recursion check even when the same parameter occurs more than once.
    pub(super) fn bind<'a>(
        &'a self,
        slots: &BTreeMap<&str, usize>,
        used: &mut Vec<usize>,
    ) -> Template<'a> {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Atom(name) => match slots.get(name.as_ref()) {
                Some(&i) => {
                    used.push(i);
                    Template::Slot(i)
                }
                None => Template::Fixed(self),
            },
            Self::Application(head, args) => {
                let before = used.len();
                let children = args.iter().map(|ty| ty.bind(slots, used)).collect();
                if used.len() == before {
                    Template::Fixed(self)
                } else {
                    Template::Apply(head, children)
                }
            }
        }
    }

    pub(super) fn leaves(&self, visit: &mut impl FnMut(&str)) {
        match self {
            Self::Atom(name) => visit(name),
            Self::Application(_, args) => {
                for arg in &**args {
                    arg.leaves(visit);
                }
            }
        }
    }

    /// One traversal for public instance keys and Surface type arguments.
    /// Binding and substitution never read back a printed spelling.
    fn visit(
        &self,
        depth: usize,
        emit: &mut impl FnMut(usize, &str, Option<Token>) -> Result<(), ClickError>,
    ) -> Result<(), ClickError> {
        let (head, args) = match self {
            Self::Atom(name) => return emit(depth, name, None),
            Self::Application(head, args) => (head, args),
        };
        let (items, close, result) = match head.as_ref() {
            Constructor::Tuple => {
                emit(depth, "(", Some(Token::LParen))?;
                (&**args, (")", Token::RParen), None)
            }
            Constructor::Function => {
                emit(depth, "fn", None)?;
                emit(depth, "(", Some(Token::LParen))?;
                let (result, params) = args.split_last().expect("a function has a result");
                (params, (")", Token::RParen), Some(result))
            }
            constructor => {
                let name = match constructor {
                    Constructor::Named(name) => name.as_str(),
                    Constructor::Library(name) => name,
                    _ => unreachable!(),
                };
                emit(depth, name, None)?;
                emit(depth, "<", Some(Token::LessThan))?;
                (&**args, (">", Token::GreaterThan), None)
            }
        };
        for (i, arg) in items.iter().enumerate() {
            if i != 0 {
                emit(depth, ", ", Some(Token::Comma))?;
            }
            arg.visit(depth + 1, emit)?;
        }
        if matches!(head.as_ref(), Constructor::Tuple) && items.len() == 1 {
            emit(depth, ",", Some(Token::Comma))?;
        }
        emit(depth, close.0, Some(close.1))?;
        if let Some(result) = result {
            emit(depth, " -> ", Some(Token::Arrow))?;
            result.visit(depth + 1, emit)?;
        }
        Ok(())
    }

    /// A finite chain of pairs can still double at every application.
    /// Reject it before materializing more than the supported instance.
    pub(super) fn spelling(&self, position: &SourcePosition) -> Result<String, ClickError> {
        const MAX_BYTES: usize = 64 * 1024;
        let mut out = String::new();
        self.visit(0, &mut |depth, text, _| {
            if depth > ALGEBRAIC_TYPE_NESTING_LIMIT {
                return Err(error_at(
                    position,
                    "composed resource argument exceeds the type nesting limit",
                ));
            }
            if out.len() + text.len() > MAX_BYTES {
                return Err(error_at(
                    position,
                    format!("composed resource argument exceeds {MAX_BYTES} bytes"),
                ));
            }
            out.push_str(text);
            Ok(())
        })?;
        Ok(out)
    }

    /// Only a scalar spelling with punctuation (e.g. a C pointer) needs
    /// the lexer. A type argument never introduces new syntax at a use.
    pub(super) fn tokens(&self) -> Result<Vec<Token>, ClickError> {
        let mut out = Vec::new();
        self.visit(0, &mut |_, text, token| {
            if let Some(token) = token {
                out.push(token);
            } else if text.contains([' ', '*', '(', '[']) {
                out.extend(tokenizer::tokenize(text, None)?.0);
            } else {
                for (i, part) in text.split("::").enumerate() {
                    if i > 0 {
                        out.push(Token::ColonColon);
                    }
                    out.push(Token::Ident(part.into()));
                }
            }
            Ok(())
        })?;
        Ok(out)
    }
}

/// Slots are relative to exactly one declaration. Substituting an actual
/// never visits that actual again, including in permutations such as B,A.
pub(super) enum Template<'a> {
    Fixed(&'a ContractType),
    Slot(usize),
    Apply(&'a Rc<Constructor>, Vec<Self>),
}

impl Template<'_> {
    pub(super) fn apply(&self, actual: &[ContractType]) -> ContractType {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Fixed(ty) => (*ty).clone(),
            Self::Slot(i) => actual[*i].clone(),
            Self::Apply(head, args) => {
                let children = args
                    .iter()
                    .map(|arg| {
                        let ty = arg.apply(actual);
                        if matches!(head.as_ref(), Constructor::Library(_))
                            && let ContractType::Atom(name) = &ty
                        {
                            return ContractType::atom(names::library_scalar(name));
                        }
                        ty
                    })
                    .collect();
                ContractType::Application((*head).clone(), children)
            }
        }
    }
}
