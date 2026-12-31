//! Prove that changing a result's constructors forwards the same loan.
//! Follow the discriminant back to its opening, then check the field
//! selected on each exit. The caller never needs these MIR blocks.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::schema::{MirBody, SwitchLabel};
use shapes::Shape;

struct Trace<'a> {
    definitions: &'a BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    borrowed: &'a BTreeSet<&'a MirLocalId>,
    // A local with a single definition always projects the same prefix
    // of the one opening in this body. Remember its depth across switches.
    prefixes: BTreeMap<&'a MirLocalId, usize>,
}

impl<'a> Trace<'a> {
    /// A move, copy or reborrow of the entire referent preserves its
    /// identity. A store through a mutable alias invalidates that chain.
    fn value(&self, mut value: &'a E) -> Result<&'a E, String> {
        for _ in 0..=self.definitions.len() {
            value = reborrowed(value);
            let E::Local { name } = value else {
                return Ok(value);
            };
            if self.borrowed.contains(name) {
                break;
            }
            match self.definitions.get(name) {
                Some(Some(Definition::Copy(rhs))) => value = rhs,
                Some(Some(Definition::Call(_))) => return Ok(value),
                _ => break,
            }
        }
        Err(NO_ORIGIN.into())
    }

    /// Select the returned reference only along its declared path. A
    /// constructor outside that path is a miss, even if it carries data.
    fn payload(&self, mut value: &'a E, path: &[&Shape<'_>]) -> Result<Option<&'a E>, String> {
        for step in path {
            work(1);
            let E::EnumConstruct {
                name,
                variant,
                fields,
            } = self.value(value)?
            else {
                return Err(NO_ORIGIN.into());
            };
            if name != &step.declaration.name {
                return Err(NO_ORIGIN.into());
            }
            if variant != step.variant() {
                return Ok(None);
            }
            value = fields.get(step.index).ok_or(NO_ORIGIN)?;
        }
        Ok(Some(value))
    }

    /// A nested test and the final payload must read the same prefix
    /// that the earlier tag tests selected. A different local, variant
    /// or field cannot change the origin of an already open loan.
    fn check_input(
        &mut self,
        mut value: &'a E,
        origin: &MirLocalId,
        mut prefix: &[&Shape<'_>],
    ) -> Result<(), String> {
        let mut copies = Vec::new();
        loop {
            match reborrowed(value) {
                E::Local { name } if name == origin && prefix.is_empty() => break,
                E::Local { name } => {
                    if let Some(&depth) = self.prefixes.get(name) {
                        if depth != prefix.len() {
                            return Err(NO_ORIGIN.into());
                        }
                        break;
                    }
                    let Some(Some(Definition::Copy(rhs))) = self.definitions.get(name) else {
                        return Err(NO_ORIGIN.into());
                    };
                    if self.borrowed.contains(name) || copies.len() == self.definitions.len() {
                        return Err(NO_ORIGIN.into());
                    }
                    copies.push((name, prefix.len()));
                    value = rhs;
                }
                E::EnumField {
                    base,
                    name,
                    variant,
                    index,
                } => {
                    let (shape, rest) = prefix.split_last().ok_or(NO_ORIGIN)?;
                    if name != &shape.declaration.name
                        || variant != shape.variant()
                        || *index != shape.index
                    {
                        return Err(NO_ORIGIN.into());
                    }
                    prefix = rest;
                    value = base;
                }
                _ => return Err(NO_ORIGIN.into()),
            }
        }
        // Only a chain reaching the original call can supply a prefix.
        self.prefixes.extend(copies);
        Ok(())
    }
}

pub(super) fn opening<'a>(
    mir: &'a MirBody,
    functions: &BTreeMap<&str, &Function>,
    shapes: &shapes::Shapes<'_>,
    (result, result_type): (&MirLocalId, &Type),
    definitions: &BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    borrowed: &BTreeSet<&'a MirLocalId>,
) -> Result<usize, String> {
    let mut trace = Trace {
        definitions,
        borrowed,
        prefixes: BTreeMap::new(),
    };
    let mut block = 0;
    // A single opening must dominate the tag test and every return.
    let mut before = BTreeSet::new();
    let scrutinee = loop {
        work(1);
        if !before.insert(block) {
            return Err(NO_ORIGIN.into());
        }
        match &mir.blocks.get(block).ok_or(NO_ORIGIN)?.terminator {
            T::Goto { target } | T::Call { target, .. } => block = *target,
            T::Switch { scrutinee, .. } => break scrutinee,
            _ => return Err(NO_ORIGIN.into()),
        }
    };
    let E::Local { name: origin } = trace.value(scrutinee)? else {
        return Err(NO_ORIGIN.into());
    };
    let Some(Some(Definition::Call(opening))) = definitions.get(origin) else {
        return Err(NO_ORIGIN.into());
    };
    if !before.contains(opening) {
        return Err(NO_ORIGIN.into());
    }
    let T::Call {
        function: MirCallee::Direct(function),
        ..
    } = &mir.blocks[*opening].terminator
    else {
        return Err(NO_ORIGIN.into());
    };
    let callee = functions.get(function.as_str()).ok_or(NO_ORIGIN)?;
    let input = shapes.path(&callee.return_type)?;
    let output = shapes.path(result_type)?;
    if input.reference != output.reference || input.steps.is_empty() {
        return Err(NO_ORIGIN.into());
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum State {
        Selected(usize),
        Missing,
        Written,
    }
    use State::*;
    let mut pending = vec![(block, Selected(0))];
    let mut visited = BTreeMap::new();
    let mut forwarded = false;
    while let Some((block, mut state)) = pending.pop() {
        work(1);
        if let Some(old) = visited.insert(block, state) {
            if old != state {
                return Err(NO_ORIGIN.into());
            }
            continue;
        }
        let node = mir.blocks.get(block).ok_or(NO_ORIGIN)?;
        for statement in &node.statements {
            work(1);
            if let S::Assign {
                target: E::Local { name },
                value,
                ..
            } = statement
                && name == result
            {
                match (state, trace.payload(value, &output.steps)?) {
                    (Missing, None) => {}
                    (Selected(depth), Some(field)) if depth == input.steps.len() => {
                        trace.check_input(field, origin, &input.steps)?;
                        forwarded = true;
                    }
                    _ => return Err(NO_ORIGIN.into()),
                }
                state = Written;
            }
        }
        match &node.terminator {
            T::Switch {
                scrutinee,
                cases,
                otherwise,
            } => {
                let Selected(depth) = state else {
                    return Err(NO_ORIGIN.into());
                };
                let next = input.steps.get(depth).ok_or(NO_ORIGIN)?;
                trace.check_input(scrutinee, origin, &input.steps[..depth])?;
                let mut found = false;
                for case in cases {
                    work(1);
                    let SwitchLabel::Variant { name } = &case.label else {
                        return Err(NO_ORIGIN.into());
                    };
                    let hit = name == next.variant();
                    found |= hit;
                    pending.push((case.target, if hit { Selected(depth + 1) } else { Missing }));
                }
                if let Some(other) = otherwise {
                    if !found && cases.len() + 1 != next.declaration.variants.len() {
                        return Err(NO_ORIGIN.into());
                    }
                    pending.push((*other, if found { Missing } else { Selected(depth + 1) }));
                }
            }
            T::Goto { target } => pending.push((*target, state)),
            T::Return if state == Written => {}
            T::Unreachable | T::Panic { .. } => {}
            _ => return Err(NO_ORIGIN.into()),
        }
    }
    if !forwarded {
        return Err(NO_ORIGIN.into());
    }
    Ok(*opening)
}
