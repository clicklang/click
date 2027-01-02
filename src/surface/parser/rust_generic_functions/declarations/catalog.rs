//! Invert the bundled closing contracts once. A closing rule is keyed
//! by the receiver constructor and multiset of consumed permissions.
//! Formal names never escape this index. The user contract supplies the
//! values, and ordinary resource checking still proves every transfer.
use super::*;
use std::sync::LazyLock;

pub(super) static CLOSINGS: LazyLock<Catalog> = LazyLock::new(Catalog::new);

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) enum Role {
    Owner,
    Before,
    Argument(usize),
    Result,
    Handle,
}

#[derive(Default)]
pub(super) struct Pattern {
    pub roles: Vec<Role>,
    pub receivers: BTreeMap<&'static str, &'static str>,
    pub grouped: bool,
}

pub(super) struct Rule {
    pub protocol: LoanProtocol,
    pub components: usize,
    /// A child can return an exclusive permission to its parent.
    pub restored: Option<String>,
}

#[derive(Default)]
pub(super) struct Catalog {
    pub resources: BTreeMap<String, Pattern>,
    rules: BTreeMap<(&'static str, Vec<String>), Rule>,
    pub snapshots: BTreeMap<String, &'static str>,
    pub observers: BTreeMap<String, LoanObserver>,
}

fn role(protocol: LoanProtocol, arg: &[Spanned]) -> Option<Role> {
    let parameter = match arg {
        [name] | [name, (Token::Dot, _), (Token::Number(_), _)] => identifier(name)?,
        [(Token::Star, _), name] if identifier(name)? == protocol.parameters[0] => {
            return Some(Role::Before);
        }
        _ => return None,
    };
    let at = protocol.parameters.iter().position(|s| s == parameter)?;
    let child = standard_library::is_range_handle(protocol.receiver);
    let result = 1 + protocol.saved + usize::from(protocol.inherited);
    Some(if at == 0 && child {
        Role::Handle
    } else if at == 0 || (protocol.inherited && at == result - 1) {
        Role::Owner
    } else if at <= protocol.saved {
        Role::Argument(at - 1)
    } else if at == result && protocol.with_result {
        Role::Result
    } else {
        Role::Before
    })
}

/// The library uses the same tokenizer and clause boundaries as a
/// sidecar. Only headers registered in the effect catalog contribute.
fn contracts(
    library: &str,
    observers: &BTreeMap<String, LoanObserver>,
    models: &mut BTreeMap<String, LoanObserver>,
) -> BTreeMap<String, Vec<Vec<Spanned>>> {
    let (mut tokens, positions) = tokenizer::tokenize(library, None).expect("Rust library tokens");
    rust_literals::normalize_tokens(&mut tokens);
    let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
    let mut out = BTreeMap::new();
    for at in 0..source.len() {
        if is_ident(source.get(at), "fn")
            && let Some((name, start)) = function_path(&source, at)
            && let Some((_, _, body)) = header(&source, start)
            && let Some(end) = matching(&source, body)
        {
            if let Some(&observer) = observers.get(&name) {
                let (_, block) = block_at(&source, at)
                    .expect("observer signature")
                    .expect("generic observer");
                let path = observer_projection(&block).expect("read-only observer");
                assert!(
                    models.insert(path, observer).is_none(),
                    "ambiguous observer projection"
                );
            } else {
                out.insert(name, split_clauses(&source[body + 1..end]));
            }
        }
    }
    out
}

impl Catalog {
    fn new() -> Self {
        let mut catalog = Self::default();
        let protocols = standard_library::loan_protocols().collect::<Vec<_>>();
        let observers = LoanObserver::all()
            .map(|o| (o.generic(), o))
            .collect::<BTreeMap<_, _>>();
        let mut libraries = BTreeSet::new();
        let mut blocks = BTreeMap::new();
        for library in protocols
            .iter()
            .map(|p| p.library)
            .chain(observers.values().map(|o| o.library()))
        {
            if libraries.insert(library.as_ptr()) {
                blocks.extend(contracts(library, &observers, &mut catalog.observers));
            }
        }
        let mut aliases = BTreeMap::new();
        'protocol: for protocol in protocols {
            let name = |suffix| {
                crate::languages::rust::names::qualified_name(
                    protocol.operation.split("::").chain([suffix]),
                )
            };
            let clauses = &blocks[&name("on_expiry")];
            let mut required = Vec::new();
            let mut components = 0;
            let mut restored = None;
            let child = standard_library::handle_owner(protocol.receiver);
            for clause in clauses {
                let Some(resource) = Resource::read(clause) else {
                    continue;
                };
                if child.is_some()
                    && is_ident(clause.first(), "produces")
                    && resource
                        .args
                        .iter()
                        .any(|arg| role(protocol, arg) == Some(Role::Handle))
                {
                    restored = Some(resource.name.to_owned());
                }
                if !is_ident(clause.first(), "consumes") {
                    continue;
                }
                let mut roles = Vec::new();
                for arg in &resource.args {
                    // A specialization with a fixed argument cannot
                    // bind that slot. Use its general resource rule.
                    let Some(binding) = role(protocol, arg) else {
                        continue 'protocol;
                    };
                    if binding == Role::Result
                        && let [_, (Token::Dot, _), (Token::Number(i), _)] = *arg
                    {
                        components = components.max(*i as usize + 1);
                    }
                    roles.push(binding);
                }
                required.push((resource.name.to_owned(), roles));
            }
            if required.is_empty() {
                continue;
            }
            let grouped = required.len() > 1;
            let mut keys = Vec::new();
            for (key, roles) in required {
                let pattern = catalog
                    .resources
                    .entry(key.clone())
                    .or_insert_with(|| Pattern {
                        roles: roles.clone(),
                        ..Pattern::default()
                    });
                assert_eq!(
                    pattern.roles, roles,
                    "incompatible argument bindings for {key}"
                );
                let owner = child.map_or(protocol.receiver, |h| h.name);
                if let Some(previous) = pattern.receivers.insert(owner, protocol.receiver) {
                    assert_eq!(previous, protocol.receiver, "ambiguous handle for {key}");
                }
                pattern.grouped |= grouped;
                keys.push(key);
            }
            keys.sort();
            let key = (protocol.receiver, keys);
            // Several getters can release exactly the same projection.
            // Only identical closing clauses can share the key.
            if let Some(previous) = aliases.get(&key) {
                let prior: &Vec<Vec<Spanned>> = previous;
                assert!(
                    prior
                        .iter()
                        .flatten()
                        .map(|t| &t.0)
                        .eq(clauses.iter().flatten().map(|t| &t.0)),
                    "ambiguous closing contract for {key:?}"
                );
                continue;
            }
            aliases.insert(key.clone(), clauses.clone());
            if let Some(descriptor) = blocks.get(&name("snapshot")) {
                for clause in descriptor {
                    if let [
                        (Token::Ident(kind), _),
                        (Token::Ident(result), _),
                        (Token::Dot, _),
                        (Token::Number(_), _),
                        (Token::EqualEqual, _),
                        ..,
                    ] = clause.as_slice()
                        && kind == "ensures"
                        && result == "result"
                        && let Some((path, _)) = function_path(clause, 4)
                    {
                        let path = crate::languages::rust::names::rust_display_name(&path)
                            .expect("library descriptor");
                        if let Some(previous) = catalog.snapshots.insert(path, protocol.operation) {
                            assert_eq!(previous, protocol.operation);
                        }
                    }
                }
            }
            catalog.rules.insert(
                key,
                Rule {
                    protocol,
                    components,
                    restored,
                },
            );
        }
        catalog
    }

    pub fn rule(&self, receiver: &'static str, mut names: Vec<String>) -> Result<&Rule, String> {
        work(1);
        names.sort();
        self.rules.get(&(receiver, names)).ok_or_else(|| {
            format!("no matching expiry for the permissions returned from `{receiver}`")
        })
    }
}
