//! Bind a closing contract to the returned resources. Only an explicit
//! input view or a consumed owner can supply a backing. A current-state
//! read of a mutable argument is not an observation of its entry value.
use super::catalog::Pattern;
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Argument {
    Value(LoanInput),
    Choice(usize, [LoanInput; 2]),
}

pub(super) struct Parameters<'a> {
    names: BTreeMap<&'a str, usize>,
    types: Vec<&'a str>,
    views: BTreeMap<&'a str, usize>,
    consumed: BTreeSet<usize>,
    unique: BTreeMap<&'a str, Option<usize>>,
}

fn variable(arg: &[Spanned]) -> Option<&str> {
    let [name] = arg else { return None };
    identifier(name)
}

fn before(arg: &[Spanned], shared: bool) -> Option<&str> {
    match arg {
        [
            old,
            (Token::LParen, _),
            (Token::Star, _),
            name,
            (Token::RParen, _),
        ] if is_ident(Some(old), "old") => identifier(name),
        [(Token::Star, _), name] if shared => identifier(name),
        _ => None,
    }
}

impl<'a> Parameters<'a> {
    pub fn new(formals: &'a [Spanned], clauses: &'a [Vec<Spanned>]) -> Self {
        let mut params = Self {
            names: BTreeMap::new(),
            types: Vec::new(),
            views: BTreeMap::new(),
            consumed: BTreeSet::new(),
            unique: BTreeMap::new(),
        };
        for (position, param) in separated(formals).into_iter().enumerate() {
            work(1);
            let name = usize::from(is_ident(param.first(), "mut"));
            let mut constructor = "";
            if let Some([id, (Token::Colon, _), ty @ ..]) = param.get(name..)
                && let Some(id) = identifier(id)
            {
                params.names.insert(id, position);
                constructor = ty
                    .iter()
                    .filter_map(identifier)
                    .find(|s| *s != "mut")
                    .unwrap_or("");
            }
            params.types.push(constructor);
        }
        for clause in clauses {
            let views = is_ident(clause.first(), "views");
            if !(views || is_ident(clause.first(), "consumes")) {
                continue;
            }
            let Some(resource) = Resource::read(clause) else {
                continue;
            };
            if let [arg] = resource.args.as_slice()
                && let [(Token::Star, _), name] = *arg
                && let Some(position) = identifier(name).and_then(|n| params.names.get(n)).copied()
                && resource.name == params.types[position]
            {
                if views {
                    if let Some(label) = resource.label {
                        params.views.insert(label, position);
                    }
                } else {
                    params.consumed.insert(position);
                    params
                        .unique
                        .entry(resource.name)
                        .and_modify(|v| *v = None)
                        .or_insert(Some(position));
                }
            }
        }
        params
    }

    fn position(&self, name: &str) -> Result<usize, String> {
        self.names
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown returned borrow parameter `{name}`"))
    }

    fn argument(&self, tokens: &[Spanned]) -> Result<Argument, String> {
        let tokens = unparen(tokens);
        if is_ident(tokens.first(), "if") {
            let Some(open) = tokens.iter().position(|t| t.0 == Token::LBrace) else {
                return Err("expected a conditional resource argument".into());
            };
            let test = unparen(&tokens[1..open]);
            let (name, flip) = match test {
                [name, (Token::EqualEqual, _), value]
                    if is_ident(Some(value), "true") || is_ident(Some(value), "false") =>
                {
                    (name, is_ident(Some(value), "false"))
                }
                [name] => (name, false),
                _ => return Err("a conditional expiry needs a boolean parameter".into()),
            };
            let guard = self.position(identifier(name).ok_or("expected a boolean parameter")?)?;
            let close = matching(tokens, open).ok_or("missing first resource branch")?;
            if !is_ident(tokens.get(close + 1), "else")
                || !matches!(tokens.get(close + 2), Some((Token::LBrace, _)))
                || matching(tokens, close + 2) != Some(tokens.len() - 1)
            {
                return Err("expected two resource branches".into());
            }
            let mut arms = [
                self.value(&tokens[open + 1..close])?,
                self.value(&tokens[close + 3..tokens.len() - 1])?,
            ];
            if flip {
                arms.reverse()
            }
            return Ok(Argument::Choice(guard, arms));
        }
        Ok(Argument::Value(self.value(tokens)?))
    }

    fn value(&self, tokens: &[Spanned]) -> Result<LoanInput, String> {
        let mut reader = Reader {
            tokens,
            parameters: self,
        };
        let value = reader.input(0, 0, false)?;
        if !reader.tokens.is_empty() {
            return Err("expected an entry value for the returned borrow".into());
        }
        Ok(value)
    }

    fn descriptor(&self, arg: &[Spanned]) -> Result<products::Descriptor, String> {
        // A child hides the original handle. Its expression comes from
        // the component equation of a registered read-only snapshot.
        let mut reader = Reader {
            parameters: self,
            tokens: arg,
        };
        let qualified = library_path(reader.path()?);
        let arg = reader.tokens;
        if !matches!(arg.first(), Some((Token::LParen, _)))
            || matching(arg, 0) != Some(arg.len() - 1)
        {
            return Err("invalid handle descriptor".into());
        }
        let operation = CLOSINGS
            .snapshots
            .get(&qualified)
            .ok_or_else(|| format!("unknown returned handle descriptor `{qualified}`"))?;
        let args = separated(&arg[1..arg.len() - 1]);
        let [owner, inputs @ .., component] = args.as_slice() else {
            return Err("expected descriptor inputs".into());
        };
        let owner = self
            .position(before(owner, false).ok_or("expected saved owner in handle descriptor")?)?;
        let LoanInput::Usize(component) = self.value(component)? else {
            return Err("expected descriptor component".into());
        };
        let inputs = inputs
            .iter()
            .map(|arg| self.value(arg))
            .collect::<Result<_, _>>()?;
        Ok(products::Descriptor {
            operation,
            owner,
            inputs,
            component: component as usize,
        })
    }

    pub fn bind(
        &self,
        resource: &Resource<'_>,
        pattern: &Pattern,
    ) -> Result<products::Output, String> {
        if pattern.roles.len() != resource.args.len() {
            return Err(format!("wrong number of arguments to `{}`", resource.name));
        }
        let mut owner = if let Some(label) = resource.label {
            Some(
                *self
                    .views
                    .get(label)
                    .ok_or_else(|| format!("missing input view `{label}` for returned borrow"))?,
            )
        } else {
            None
        };
        let mut result = None;
        let mut descriptor = None;
        let mut inputs = BTreeMap::new();
        for (&arg, &role) in resource.args.iter().zip(&pattern.roles) {
            work(1);
            let arg = unparen(arg);
            let position = match role {
                Role::Before => self.position(
                    before(arg, resource.label.is_some())
                        .ok_or("a returned borrow needs the owner's entry value")?,
                )?,
                Role::Owner => {
                    self.position(variable(arg).ok_or("expected an owner parameter")?)?
                }
                Role::Argument(slot) => {
                    if inputs.insert(slot, self.argument(arg)?).is_some() {
                        return Err("repeated expiry input".into());
                    }
                    continue;
                }
                Role::Handle | Role::Result => {
                    if role == Role::Result
                        && let Some(path) = target(arg)
                    {
                        result = Some(path);
                        continue;
                    }
                    let value = self.descriptor(arg)?;
                    let receiver = value.owner;
                    descriptor = Some(value);
                    receiver
                }
            };
            if owner.replace(position).is_some_and(|prev| prev != position) {
                return Err("returned permission names different owners".into());
            }
        }
        // A permission without a receiver argument, such as an
        // exclusive range, requires one unambiguous consumed owner.
        let owner = owner
            .or_else(|| {
                if pattern.receivers.len() != 1 {
                    return None;
                };
                let (name, _) = pattern.receivers.first_key_value()?;
                self.unique.get(name).copied().flatten()
            })
            .ok_or("missing or ambiguous owner for returned borrow")?;
        let ty = self.types[owner];
        let receiver = pattern
            .receivers
            .get(ty)
            .ok_or("returned permission does not match its owner type")?;
        if resource.label.is_none() && !self.consumed.contains(&owner) {
            return Err(format!(
                "returning `{}` without a view requires the `{ty}` owner",
                resource.name
            ));
        }
        Ok(products::Output {
            name: resource.name.to_owned(),
            receiver,
            owner,
            shared: resource.label.is_some(),
            result,
            inputs,
            descriptor,
        })
    }
}

fn unparen(mut arg: &[Spanned]) -> &[Spanned] {
    for _ in 0..64 {
        if !matches!(arg.first(), Some((Token::LParen, _)))
            || matching(arg, 0) != Some(arg.len() - 1)
        {
            break;
        }
        arg = &arg[1..arg.len() - 1];
    }
    arg
}

/// An exhaustive match can repackage a reference in another enum.
/// The typed result projection checks the carrier, and the ordinary
/// resource clause checks the actual expression in every arm.
fn target(arg: &[Spanned]) -> Option<LoanTarget> {
    let value = if is_ident(arg.first(), "match") {
        let open = arg.iter().position(|t| t.0 == Token::LBrace)?;
        unparen(&arg[1..open])
    } else {
        arg
    };
    match value {
        [name] if is_ident(Some(name), "result") => Some(LoanTarget::Result),
        [name, (Token::Dot, _), (Token::Number(n), _)] if is_ident(Some(name), "result") => {
            Some(LoanTarget::Field(*n as usize))
        }
        _ => None,
    }
}

fn library_path(path: String) -> String {
    if path.starts_with("click::") {
        path
    } else {
        format!("click::rust::{path}")
    }
}

struct Reader<'a> {
    tokens: &'a [Spanned],
    parameters: &'a Parameters<'a>,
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

    /// Only the pure entry expressions supported by the expiry ABI.
    fn input(&mut self, min: usize, depth: usize, entry: bool) -> Result<LoanInput, String> {
        use rust_literals::IntegerSuffix;
        work(1);
        if depth > 64 {
            return Err("returned loan expression nested too deeply".into());
        }
        let mut left = if self.consume(Token::LParen) {
            let value = self.input(0, depth + 1, entry)?;
            self.expect(Token::RParen)?;
            value
        } else if matches!(self.tokens.first(), Some((Token::Ident(_), _))) {
            let path = self.path()?;
            if path == "old" && self.consume(Token::LParen) {
                let value = self.input(0, depth + 1, true)?;
                self.expect(Token::RParen)?;
                value
            } else if matches!(self.tokens.first(), Some((Token::LParen, _))) {
                let path = library_path(path);
                let observer = *CLOSINGS
                    .observers
                    .get(&path)
                    .ok_or_else(|| format!("unknown returned borrow observer `{path}`"))?;
                let close = matching(self.tokens, 0).ok_or("unterminated observer")?;
                let owner = before(&self.tokens[1..close], entry)
                    .ok_or("an observer needs the owner's entry value")?;
                let receiver = self.parameters.position(owner)?;
                self.tokens = &self.tokens[close + 1..];
                LoanInput::Observed { receiver, observer }
            } else if self.consume(Token::Dot) {
                if !entry {
                    return Err(
                        "a returned borrow index must observe its input at entry with `old`".into(),
                    );
                }
                let receiver = self.parameters.position(&path)?;
                let method = self.path()?;
                self.expect(Token::LParen)?;
                self.expect(Token::RParen)?;
                let name = format!("{}::{method}", self.parameters.types[receiver]);
                let observer = LoanObserver::named(&name)
                    .ok_or_else(|| format!("unknown returned borrow observer `{name}`"))?;
                LoanInput::Observed { receiver, observer }
            } else {
                LoanInput::Parameter(self.parameters.position(&path)?)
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
                Some(Token::UInt64Number(n) | Token::UnsuffixedUInt64(n)) => Some(*n),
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
            left = LoanInput::binary(
                operator,
                left,
                self.input(precedence + 1, depth + 1, entry)?,
            )?;
        }
        Ok(left)
    }
}
