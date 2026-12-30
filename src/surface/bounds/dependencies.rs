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
    parameters: BTreeMap<(&'a str, &'a str), usize>,
    uses: BTreeMap<&'a str, Vec<Use<'a>>>,
    demands: BTreeMap<&'a str, BTreeSet<Demand<'a>>>,
    pub edges: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

impl<'a> Dependencies<'a> {
    pub fn new(catalog: &'a Catalog) -> Self {
        Self {
            catalog,
            parameters: BTreeMap::new(),
            uses: BTreeMap::new(),
            demands: BTreeMap::new(),
            edges: BTreeMap::new(),
        }
    }

    pub fn declare(&mut self, name: &'a str, parameters: &'a [String]) {
        self.edges.entry(name).or_default();
        for (index, parameter) in parameters.iter().enumerate() {
            self.parameters.insert((name, parameter), index);
        }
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
            let (target, arguments) = if self.catalog.observation(name).is_some() {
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
                    .select(Operation::Predicate, name, |_| Some(ty), None)
                    .map_err(declaration_error)?
                    .expect("concrete predicate member");
                (target, &[][..])
            } else {
                (name, site.arguments)
            };
            self.edges.get_mut(caller).unwrap().insert(target);
            let parent = Use { caller, arguments };
            self.uses.entry(target).or_default().push(parent);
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
