//! One expiry can consume several permissions, including a handle
//! restored by the expiry of a reborrow. Group those permissions by
//! owner. Associate children by the *value* of a saved component, never
//! by the order in which a definition happened to obtain its borrows.
use super::catalog::{Pattern, Rule};
use super::*;

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Descriptor {
    pub operation: &'static str,
    pub owner: usize,
    pub inputs: Vec<LoanInput>,
    pub component: usize,
}

pub(super) struct Output {
    pub name: String,
    pub receiver: &'static str,
    pub owner: usize,
    pub shared: bool,
    pub result: Option<LoanTarget>,
    pub inputs: BTreeMap<usize, Argument>,
    pub descriptor: Option<Descriptor>,
}

#[derive(Default)]
pub(super) struct Outputs {
    openings: Vec<LoanOpening>,
    choice: Option<(usize, LoanOpening)>,
    groups: BTreeMap<(usize, &'static str), Group>,
}

#[derive(Default)]
struct Group {
    names: Vec<String>,
    inputs: BTreeMap<usize, Argument>,
    shared: Option<bool>,
    results: Vec<LoanTarget>,
    descriptor: Option<Descriptor>,
    held: BTreeSet<usize>,
    children: BTreeMap<usize, LoanComponent<LoanCall>>,
}

fn access(rule: &Rule, shared: bool) -> Result<(), String> {
    if shared == rule.protocol.mutable {
        return Err("returned permission needs the matching view or exclusive owner".into());
    }
    Ok(())
}

fn arguments(rule: &Rule, inputs: BTreeMap<usize, Argument>) -> Result<Vec<Argument>, String> {
    if !inputs.keys().copied().eq(0..rule.protocol.saved) {
        return Err("missing inputs to the returned permission's expiry".into());
    }
    Ok(inputs.into_values().collect())
}

impl Outputs {
    pub fn add(&mut self, output: Output, pattern: &Pattern) -> Result<(), String> {
        let Output {
            name,
            receiver,
            owner,
            shared,
            result,
            inputs,
            descriptor,
        } = output;
        let parent = standard_library::handle_owner(receiver);
        if !pattern.grouped && parent.is_none() {
            if descriptor.is_some() {
                return Err("expected the result of a returned borrow".into());
            }
            let rule = CLOSINGS.rule(receiver, vec![name])?;
            access(rule, shared)?;
            let target = result.unwrap_or(LoanTarget::Result);
            let mut args = vec![LoanInput::Parameter(owner)];
            let mut guard = None;
            let mut alternative = Vec::new();
            for arg in arguments(rule, inputs)? {
                match arg {
                    Argument::Value(value) => {
                        if guard.is_some() {
                            alternative.push(value.clone())
                        }
                        args.push(value);
                    }
                    Argument::Choice(test, [a, b]) => {
                        if let Some(existing) = guard {
                            if test != existing {
                                return Err("inconsistent guards for returned borrow".into());
                            }
                        } else {
                            guard = Some(test);
                            alternative = args.clone();
                        }
                        args.push(a);
                        alternative.push(b);
                    }
                }
            }
            let opening = |inputs| LoanOpening {
                target: target.clone(),
                call: LoanCall {
                    operation: rule.protocol.operation.to_owned(),
                    inputs,
                },
            };
            if let Some(test) = guard {
                self.choice = Some((test, opening(alternative)));
            }
            self.openings.push(opening(args));
            return Ok(());
        }

        let group = self
            .groups
            .entry((owner, parent.map_or(receiver, |p| p.name)))
            .or_default();
        if group
            .shared
            .replace(shared)
            .is_some_and(|prev| prev != shared)
        {
            return Err("inconsistent access to returned components".into());
        }
        let component = if let Some(value) = descriptor {
            let index = value.component;
            if let Some(first) = &group.descriptor {
                if first.operation != value.operation || first.inputs != value.inputs {
                    return Err("different snapshots for components of one returned borrow".into());
                }
            } else {
                group.descriptor = Some(value);
            }
            Some(index)
        } else {
            None
        };
        if parent.is_some() {
            let rule = CLOSINGS.rule(receiver, vec![name])?;
            access(rule, shared)?;
            let Some(LoanTarget::Field(field)) = result else {
                return Err("a returned child needs a result field".into());
            };
            let index = component.ok_or("missing saved handle for a returned child")?;
            let inputs = arguments(rule, inputs)?
                .into_iter()
                .map(|arg| match arg {
                    Argument::Value(value) => Ok(value),
                    Argument::Choice(..) => Err("a returned child needs one set of inputs"),
                })
                .collect::<Result<_, _>>()?;
            let call = LoanCall {
                operation: rule.protocol.operation.to_owned(),
                inputs,
            };
            if group
                .children
                .insert(
                    index,
                    LoanComponent {
                        field,
                        child: Some(call),
                    },
                )
                .is_some()
            {
                return Err("repeated returned child for one component".into());
            }
            if let Some(restored) = &rule.restored {
                group.names.push(restored.clone());
                group.hold(index)?;
            }
        } else {
            group.names.push(name);
            if let Some(index) = component {
                group.hold(index)?;
            }
            if let Some(target) = result {
                group.results.push(target);
            }
            for (slot, arg) in inputs {
                if group
                    .inputs
                    .insert(slot, arg.clone())
                    .is_some_and(|old| old != arg)
                {
                    return Err("inconsistent expiry inputs for returned components".into());
                }
            }
        }
        Ok(())
    }

    pub fn finish(mut self) -> Result<Option<LoanResult<LoanOpening>>, String> {
        for ((owner, receiver), group) in self.groups {
            work(1);
            self.openings.push(group.open(owner, receiver)?);
        }
        if self.openings.is_empty() {
            return Ok(None);
        }
        if self.openings.len() == 1 && self.openings[0].target == LoanTarget::Result {
            let first = self.openings.pop().unwrap();
            return Ok(Some(match self.choice {
                Some((guard, second)) => LoanResult::Choice {
                    guard,
                    arms: [first, second],
                },
                None => LoanResult::Whole(first),
            }));
        }
        if self.choice.is_some() || self.openings.iter().any(|o| o.target == LoanTarget::Result) {
            return Err("use distinct fields for multiple returned borrows".into());
        }
        Ok(Some(LoanResult::Fields(self.openings)))
    }
}

impl Group {
    fn hold(&mut self, index: usize) -> Result<(), String> {
        if !self.held.insert(index) {
            return Err("duplicate permission for saved component".into());
        }
        Ok(())
    }

    fn open(mut self, owner: usize, receiver: &'static str) -> Result<LoanOpening, String> {
        let rule = CLOSINGS.rule(receiver, self.names)?;
        access(rule, self.shared.unwrap())?;
        let mut inputs = vec![LoanInput::Parameter(owner)];
        for arg in arguments(rule, self.inputs)? {
            let Argument::Value(value) = arg else {
                return Err("a returned product needs one set of inputs".into());
            };
            inputs.push(value);
        }
        if let Some(descriptor) = self.descriptor {
            if rule.protocol.operation != descriptor.operation
                || !self.held.iter().eq(self.children.keys())
            {
                return Err("each returned child needs its matching parent permission".into());
            }
            inputs.extend(descriptor.inputs);
        }
        let target = if rule.components == 0 {
            if self.results.len() != 1 || !self.children.is_empty() {
                return Err("expected one returned component".into());
            }
            self.results.pop().unwrap()
        } else {
            let mut order = self.results.into_iter();
            let mut parts = Vec::new();
            for i in 0..rule.components {
                work(1);
                if let Some(child) = self.children.remove(&i) {
                    parts.push(child);
                } else if let Some(LoanTarget::Field(field)) = order.next() {
                    parts.push(LoanComponent { field, child: None });
                } else {
                    return Err("missing field of a returned product".into());
                }
            }
            if order.next().is_some() || !self.children.is_empty() {
                return Err("invalid component of a returned product".into());
            }
            LoanTarget::Product(parts)
        };
        Ok(LoanOpening {
            target,
            call: LoanCall {
                operation: rule.protocol.operation.to_owned(),
                inputs,
            },
        })
    }
}
