//! Project a consuming contract on the current receiver. A type can
//! describe a deep or shared graph, even for a small Rust expression.
//! Walk it on a work list, writing each guard in declaration order.

use super::super::rust_reference_authority::DeclaredRustType;
use super::*;
use std::rc::Rc;

pub(super) struct Projection<'a> {
    position: &'a SourcePosition,
    reserved: BTreeSet<String>,
    next: usize,
    // A conjunction of active payloads uses Boolean values. Keep the
    // quantifiers of those values just outside the outermost match.
    variables: Vec<Vec<Spanned>>,
    depth: usize,
    active: BTreeSet<String>,
    // Whether the traversal also registered the direct call here.
    unconditional: BTreeMap<String, bool>,
}

impl<'a> Projection<'a> {
    pub(super) fn new(position: &'a SourcePosition, value: &[Spanned]) -> Self {
        let reserved = value
            .iter()
            .filter_map(|t| match &t.0 {
                Token::Ident(s) => Some(s.clone()),
                _ => None,
            })
            .collect();
        Self {
            position,
            reserved,
            next: 0,
            variables: Vec::new(),
            depth: 0,
            active: BTreeSet::new(),
            unconditional: Default::default(),
        }
    }

    fn token(&self, t: Token) -> Spanned {
        (t, self.position.clone())
    }

    pub(super) fn word(&self, s: &str) -> Spanned {
        self.token(Token::Ident(s.to_owned()))
    }

    fn fresh(&mut self, prefix: &str) -> String {
        loop {
            let name = format!("{prefix}{}", self.next);
            self.next += 1;
            if !self.reserved.contains(&name) {
                return name;
            }
        }
    }

    fn variable(&mut self, ty: &[Spanned]) -> (Spanned, Vec<Spanned>) {
        let name = self.fresh("element_index");
        let variable = self.word(&name);
        let mut open = vec![
            self.word("forall"),
            self.token(Token::LParen),
            variable.clone(),
            self.token(Token::Colon),
        ];
        open.extend_from_slice(ty);
        open.extend([self.token(Token::RParen), self.token(Token::LBrace)]);
        (variable, open)
    }
}

/// The top-level call and each field contribute a conjunct. In an
/// arbitrary expression a trivial operation must still supply a value.
#[derive(Clone, Copy)]
enum Context {
    Field(usize),
    Payload(usize),
    Expression,
    Predicate,
}

enum Part<'a> {
    Value {
        ty: String,
        value: Vec<Spanned>,
        direct: bool,
        context: Context,
    },
    EndValue {
        ty: String,
        direct: bool,
        context: Context,
        before: usize,
        start: usize,
        depth: usize,
    },
    EndGroup {
        method: Option<&'a ConsumingMethod<'a>>,
        start: usize,
        grouped: bool,
    },
    Clause(&'a Requirement, Rc<[Spanned]>, usize),
    Text(Vec<Spanned>),
    EndClause {
        before: usize,
        variables: usize,
        consequent: Option<usize>,
        close: usize,
    },
    Arm(&'a schema::Enum, &'a schema::Variant, bool),
    EndArm(usize),
    EndMatch {
        start: usize,
        variables: usize,
        terms: usize,
    },
}

impl Operations<'_> {
    /// Write the value requirements and retain the direct calls. A
    /// consuming method is responsible for its own child calls. A
    /// structural type passes them on to the enclosing contract.
    pub(super) fn write(
        &self,
        ty: &str,
        value: &[Spanned],
        projection: &mut Projection<'_>,
        edges: &mut BTreeSet<String>,
        out: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        use Part::*;
        use Token::*;
        let mut pending = vec![Value {
            ty: ty.into(),
            value: value.to_vec(),
            direct: true,
            context: Context::Predicate,
        }];
        // Count nonempty terms so an enum with only unconditional
        // children can elide its whole match, including empty arms.
        let mut terms = 0;
        while let Some(part) = pending.pop() {
            match part {
                Value {
                    ty,
                    value,
                    direct,
                    context,
                } => {
                    work(1);
                    if projection
                        .unconditional
                        .get(&ty)
                        .is_some_and(|linked| *linked || !direct)
                    {
                        if matches!(context, Context::Expression) {
                            out.push(projection.word("true"));
                        }
                        continue;
                    }
                    if !projection.active.insert(ty.clone()) {
                        return Err(error_at(
                            projection.position,
                            format!("recursive {} precondition", self.member.name()),
                        ));
                    }
                    let before = out.len();
                    if let Context::Field(first) | Context::Payload(first) = context
                        && first != before
                    {
                        out.push(projection.word("and"));
                    }
                    let start = out.len();
                    pending.push(EndValue {
                        ty: ty.clone(),
                        direct,
                        context,
                        before,
                        start,
                        depth: projection.depth,
                    });
                    // We can lift a universal through a structural field
                    // or a match arm. An arbitrary subexpression can be
                    // negative. Keep its quantifiers inside that expression.
                    if matches!(context, Context::Expression) {
                        projection.depth = 0;
                    }
                    if let Some(method) = self.methods.get(&ty) {
                        if direct {
                            edges.insert(method.name.clone());
                        }
                        let required = method
                            .requirements
                            .get_or_init(|| method.read(&ty))
                            .as_ref()
                            .map_err(Clone::clone)?;
                        if !method.unconditional.get() {
                            let grouped = required.len() > 1;
                            if grouped {
                                out.push(projection.token(LParen));
                            }
                            pending.push(EndGroup {
                                method: Some(method),
                                start,
                                grouped,
                            });
                            let value: Rc<[Spanned]> = value.into();
                            pending.extend(
                                required.iter().rev().map(|requirement| {
                                    Clause(requirement, value.clone(), out.len())
                                }),
                            );
                        }
                        continue;
                    }
                    let embedded = matches!(context, Context::Payload(_));
                    match self.ownership.shape(&ty, embedded) {
                        Some(ValueShape::Trivial) => {}
                        Some(ValueShape::Enum { declaration, .. }) => {
                            if declaration.has_drop {
                                return Err(missing(projection.position, &ty));
                            }
                            projection.depth += 1;
                            out.extend([projection.token(LParen), projection.word("match")]);
                            out.extend(value);
                            out.push(projection.token(LBrace));
                            pending.push(EndMatch {
                                start,
                                variables: projection.variables.len(),
                                terms,
                            });
                            pending.extend(
                                declaration
                                    .variants
                                    .iter()
                                    .rev()
                                    .map(|v| Arm(declaration, v, direct)),
                            );
                        }
                        Some(ValueShape::Record(_)) if self.destructors.records.contains(&ty) => {
                            return Err(error_at(
                                projection.position,
                                format!(
                                    "destruction of `{}` requires its explicit memory contract",
                                    display_rust_names(&ty)
                                ),
                            ));
                        }
                        Some(ValueShape::Record(layout)) => {
                            // A structural operation is a single predicate
                            // even when several fields add conjuncts.
                            let fields = layout.fields_in_order();
                            let grouped = fields.len() > 1;
                            if grouped {
                                out.push(projection.token(LParen));
                            }
                            pending.push(EndGroup {
                                method: None,
                                start,
                                grouped,
                            });
                            let first = out.len();
                            for (field, layout) in fields.into_iter().rev() {
                                let Some(child) = layout.rust_type() else {
                                    continue;
                                };
                                let mut item = vec![projection.token(LParen)];
                                item.extend_from_slice(&value);
                                item.extend([
                                    projection.token(RParen),
                                    projection.token(Dot),
                                    projection.word(field),
                                ]);
                                pending.push(Value {
                                    ty: child.into(),
                                    value: item,
                                    direct,
                                    context: Context::Field(first),
                                });
                            }
                        }
                        Some(ValueShape::Declared(resource)) => {
                            let declared = DeclaredRustType::of_instance(&resource);
                            let Some(Some(cell)) = declared.owned_cell() else {
                                return Err(missing(projection.position, &ty));
                            };
                            // Use the same `owns T(*self)` as transfers and equality.
                            let mut item = vec![projection.token(Star), projection.token(LParen)];
                            item.extend(value);
                            item.push(projection.token(RParen));
                            pending.push(Value {
                                ty: cell.instance_name(),
                                value: item,
                                direct,
                                context: Context::Predicate,
                            });
                        }
                        Some(ValueShape::Parameter) => {
                            out.extend([
                                projection.word(self.member.name()),
                                projection.token(LessThan),
                                projection.word(&ty),
                                projection.token(GreaterThan),
                                projection.token(LParen),
                            ]);
                            out.extend(value);
                            out.push(projection.token(RParen));
                        }
                        None => return Err(missing(projection.position, &ty)),
                    }
                }
                EndValue {
                    ty,
                    direct,
                    context,
                    before,
                    start,
                    depth,
                } => {
                    projection.depth = depth;
                    projection.active.remove(&ty);
                    if out.len() == start {
                        projection.unconditional.insert(ty, direct);
                        out.truncate(before);
                        if matches!(context, Context::Expression) {
                            out.push(projection.word("true"));
                        }
                    } else {
                        terms += 1;
                    }
                }
                EndGroup {
                    method,
                    start,
                    grouped,
                } => {
                    if out.len() == start + usize::from(grouped) {
                        out.truncate(start);
                        if let Some(method) = method {
                            method.unconditional.set(true);
                        }
                    } else if grouped {
                        out.push(projection.token(RParen));
                    }
                }
                Clause(requirement, receiver, first) => {
                    projection.clause(
                        self.member,
                        requirement,
                        &receiver,
                        first,
                        out,
                        &mut pending,
                    )?;
                }
                Text(tokens) => out.extend(tokens),
                EndClause {
                    before,
                    variables,
                    consequent,
                    close,
                } => {
                    if consequent == Some(out.len()) {
                        // A lone true predicate or a universal implication
                        // with a true consequent adds no precondition.
                        out.truncate(before);
                        projection.variables.truncate(variables);
                    } else if close == 0 {
                        out.push(projection.token(RParen));
                    } else {
                        out.extend((0..close).map(|_| projection.token(RBrace)));
                    }
                }
                Arm(declaration, variant, direct) => {
                    work(1 + variant.fields.len());
                    let bindings = variant
                        .fields
                        .iter()
                        .map(|_| projection.fresh("payload"))
                        .collect::<Vec<_>>();
                    out.extend(
                        variant_pattern(declaration, variant, &bindings)
                            .into_iter()
                            .map(|t| projection.token(t)),
                    );
                    out.extend([projection.token(FatArrow), projection.token(LParen)]);
                    let start = out.len();
                    pending.push(EndArm(start));
                    for (field, binding) in variant.fields.iter().zip(bindings).rev() {
                        if let Some(ty) = field.resource_type_name() {
                            pending.push(Value {
                                ty,
                                value: vec![projection.word(&binding)],
                                direct,
                                context: Context::Payload(start),
                            });
                        }
                    }
                }
                EndArm(start) => {
                    if start == out.len() {
                        out.push(projection.word("true"));
                    }
                    out.extend([projection.token(RParen), projection.token(Comma)]);
                }
                EndMatch {
                    start,
                    variables,
                    terms: previous,
                } => {
                    projection.depth -= 1;
                    if previous == terms {
                        out.truncate(start);
                        projection.variables.truncate(variables);
                    } else {
                        out.extend([projection.token(RBrace), projection.token(RParen)]);
                        if projection.depth == 0 && variables < projection.variables.len() {
                            let body = out.split_off(start);
                            let count = projection.variables.len() - variables;
                            out.extend(projection.variables.drain(variables..).flatten());
                            out.extend(body);
                            out.extend((0..count).map(|_| projection.token(RBrace)));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

fn missing(position: &SourcePosition, ty: &str) -> ClickError {
    error_at(
        position,
        format!(
            "missing consuming Destruct contract for `{}`",
            display_rust_names(ty)
        ),
    )
}

impl Projection<'_> {
    fn clause(
        &mut self,
        member: Member<'_>,
        requirement: &Requirement,
        receiver: &[Spanned],
        first: usize,
        out: &mut Vec<Spanned>,
        pending: &mut Vec<Part<'_>>,
    ) -> Result<(), ClickError> {
        use Token::*;
        let before = out.len();
        if before != first {
            out.push(self.word("and"));
        }
        let variables = self.variables.len();
        let mut names = Vec::new();
        let mut close = 0;
        for ty in &requirement.variables {
            let (variable, open) = self.variable(ty);
            names.push(variable);
            if self.depth == 0 {
                out.extend(open);
                close += 1;
            } else {
                self.variables.push(open);
            }
        }
        for _ in 0..requirement.locals {
            let name = self.fresh("binding");
            names.push(self.word(&name));
        }
        let mut body = Vec::new();
        for (token, binding) in requirement.body.iter().zip(&requirement.bindings) {
            match binding {
                Binding::Value(0) => {
                    if receiver.len() > 1 {
                        body.push(self.token(LParen));
                    }
                    body.extend_from_slice(receiver);
                    if receiver.len() > 1 {
                        body.push(self.token(RParen));
                    }
                }
                Binding::Value(index) => body.push(names[*index - 1].clone()),
                _ => body.push(token.clone()),
            }
        }
        work(body.len());
        if close == 0 {
            out.push(self.token(LParen));
        }
        // A clause can contain several ordinary operations. Keep its other
        // terms intact, including the left-hand side of implications.
        let base = pending.len();
        let mut next = 0;
        let mut consequent = None;
        for call in member.applications(&body, 0..body.len(), type_at) {
            let call = call?;
            let at = call.start;
            let tail = next == 0
                && call.end == body.len()
                && (at == 0
                    || (!requirement.variables.is_empty()
                        && is_ident(body.get(at - 1), "implies")));
            if next == 0 {
                out.extend_from_slice(&body[..at]);
            } else if next < at {
                pending.push(Part::Text(body[next..at].to_vec()));
            }
            if tail {
                consequent = Some(out.len());
            }
            pending.push(Part::Value {
                ty: call.ty,
                value: call.value.to_vec(),
                direct: false,
                context: if tail {
                    Context::Predicate
                } else {
                    Context::Expression
                },
            });
            next = call.end;
        }
        if next == 0 {
            out.extend(body);
        } else if next < body.len() {
            pending.push(Part::Text(body.split_off(next)));
        }
        pending.push(Part::EndClause {
            before,
            variables,
            consequent,
            close,
        });
        pending[base..].reverse();
        Ok(())
    }
}
