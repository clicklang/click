//! A call of a member on a type parameter needs the caller's implementation.
//! Remember the slot at the parameter, not an edge to every implementation.
//! Each use substitutes only those slots its callee (transitively) demands.
//! A call at a known receiver contributes the actual implementation edge.
use super::*;
use crate::instrumentation::record_deterministic_work as work;

#[derive(Clone, Copy)]
struct Use<'a> {
    caller: &'a str,
    arguments: &'a [ClickType],
}

type Demand<'a> = (usize, &'a str);

pub(in crate::surface) struct Dependencies<'a> {
    catalog: &'a Catalog,
    kind: Operation,
    parameters: BTreeMap<(&'a str, &'a str), usize>,
    pub(super) selected: BTreeSet<(&'a str, &'a str)>,
    uses: BTreeMap<&'a str, Vec<Use<'a>>>,
    // Two slots can share a helper, with identical arguments from the
    // same syntax node. Key on that borrowed slice's identity to avoid
    // both duplicate propagation and re-hashing its entire subtree.
    propagated: BTreeSet<(&'a str, &'a str, *const ClickType)>,
    pub(super) demands: BTreeMap<&'a str, BTreeSet<Demand<'a>>>,
    pub edges: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

impl<'a> Dependencies<'a> {
    pub fn predicates(catalog: &'a Catalog) -> Self {
        Self::new(catalog, Operation::Predicate)
    }

    pub(super) fn functions(catalog: &'a Catalog) -> Self {
        Self::new(catalog, Operation::Function)
    }

    fn new(catalog: &'a Catalog, kind: Operation) -> Self {
        Self {
            catalog,
            kind,
            selected: BTreeSet::new(),
            parameters: BTreeMap::new(),
            uses: BTreeMap::new(),
            propagated: BTreeSet::new(),
            demands: BTreeMap::new(),
            edges: BTreeMap::new(),
        }
    }

    pub fn declare(&mut self, name: &'a str, parameters: &'a [String]) {
        self.edges.entry(name).or_default();
        if !parameters.is_empty() {
            self.uses.entry(name).or_default();
        }
        for (index, parameter) in parameters.iter().enumerate() {
            self.parameters.insert((name, parameter), index);
        }
    }

    pub fn functions_only(&self) -> bool {
        matches!(self.kind, Operation::Function)
    }

    pub fn call(
        &mut self,
        caller: &'a str,
        name: &'a str,
        arguments: &'a CallArguments,
    ) -> Result<(), ClickError> {
        let mut pending = vec![(
            Use {
                caller,
                arguments: &arguments.types,
            },
            name,
        )];
        while let Some((site, name)) = pending.pop() {
            work(1);
            if !self.edges.contains_key(name) {
                continue;
            }
            let caller = site.caller;
            let (target, arguments) = if name.split_once("::").is_some_and(|(owner, slot)| {
                !native_width(owner, slot)
                    && self
                        .catalog
                        .declaration(owner)
                        .is_some_and(|b| self.kind.declared(b, slot))
            }) {
                let [ty] = site.arguments else {
                    return Err(declaration_error(format!(
                        "missing receiver type for `{name}`"
                    )));
                };
                if let Some(parameter) = generics::forwarded_parameter(ty) {
                    let index = self.parameters.get(&(caller, parameter)).ok_or_else(|| {
                        declaration_error(format!(
                            "unknown type parameter `{parameter}` in `{caller}`"
                        ))
                    })?;
                    let demand = (*index, name);
                    if self.demands.entry(caller).or_default().insert(demand) {
                        for parent in self.uses.get(caller).into_iter().flatten() {
                            pending.push(parent.forward(caller, demand)?);
                        }
                    }
                    continue;
                }
                let target = self
                    .catalog
                    .select(self.kind, name, |_| Some(ty), None)
                    .map_err(declaration_error)?
                    .expect("declared concrete member");
                if !self.edges.contains_key(target.name) {
                    continue;
                }
                self.selected.insert((caller, target.name));
                (target.name, target.arguments)
            } else {
                (name, site.arguments)
            };
            self.edges.get_mut(caller).unwrap().insert(target);
            let parent = Use { caller, arguments };
            let Some(sites) = self.uses.get_mut(target) else {
                continue;
            };
            if !self.propagated.insert((caller, target, arguments.as_ptr())) {
                continue;
            }
            sites.push(parent);
            // A helper may precede or follow its use. Each new (use, slot)
            // pair propagates once, whichever half was discovered last.
            for &demand in self.demands.get(target).into_iter().flatten() {
                pending.push(parent.forward(target, demand)?);
            }
        }
        Ok(())
    }
}

impl<'a> Use<'a> {
    fn forward(
        self,
        callee: &str,
        (slot, member): Demand<'a>,
    ) -> Result<(Self, &'a str), ClickError> {
        let ty = self.arguments.get(slot).ok_or_else(|| {
            declaration_error(format!(
                "cannot infer the type argument for `{member}` through `{callee}` in `{}`",
                self.caller
            ))
        })?;
        Ok((
            Self {
                caller: self.caller,
                arguments: std::slice::from_ref(ty),
            },
            member,
        ))
    }
}
