//! Prove that changing a result's constructors forwards the same loan.
//! Follow the discriminant back to its opening, then check the field
//! selected on each exit. The caller never needs these MIR blocks.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::schema::{MirBody, SwitchLabel};
use shapes::{Shape, Shapes};

/// An input path is a chain of exact selected fields, not just a
/// nesting depth. Equal-depth alternatives cannot stand in for each other.
type Prefix = Option<usize>;

struct Selection<'a> {
    parent: Prefix,
    datatype: &'a str,
    variant: &'a str,
    index: usize,
    ty: &'a Type,
}

struct Trace<'a, 'index> {
    definitions: &'index BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    borrowed: &'index BTreeSet<&'a MirLocalId>,
    selections: Vec<Selection<'a>>,
    prefixes: BTreeMap<&'a MirLocalId, Prefix>,
    values: BTreeMap<&'a MirLocalId, &'a E>,
}

impl<'a> Trace<'a, '_> {
    /// A move, copy or reborrow of the entire referent preserves its
    /// identity. A store through a mutable alias invalidates that chain.
    fn value(&mut self, mut value: &'a E) -> Result<&'a E, String> {
        let mut copies = Vec::new();
        let resolved = loop {
            work(1);
            value = reborrowed(value);
            let E::Local { name } = value else {
                break value;
            };
            if let Some(&known) = self.values.get(name) {
                break known;
            }
            if self.borrowed.contains(name) || copies.len() == self.definitions.len() {
                return Err(NO_ORIGIN.into());
            }
            match self.definitions.get(name) {
                Some(Some(Definition::Copy(rhs))) => {
                    copies.push(name);
                    value = rhs;
                }
                Some(Some(Definition::Call(_))) => break value,
                _ => return Err(NO_ORIGIN.into()),
            }
        };
        self.values
            .extend(copies.into_iter().map(|name| (name, resolved)));
        Ok(resolved)
    }

    /// A constructor chooses its own borrowed field, or carries only
    /// data. A whole field can pass through with its tag unobserved.
    fn payload<'b>(
        &mut self,
        shapes: &'b Shapes<'a>,
        mut value: &'a E,
        mut ty: &'b Type,
    ) -> Result<Option<(&'a E, &'b Type)>, String> {
        let mut visited = BTreeSet::new();
        while let Type::Enum { name: expected } = ty {
            work(1);
            if !visited.insert(expected) {
                return Err(NO_ORIGIN.into());
            }
            let E::EnumConstruct {
                name,
                variant,
                fields,
            } = self.value(value)?
            else {
                break;
            };
            if name != expected {
                return Err(NO_ORIGIN.into());
            }
            let Some(slot) = shapes.get(ty)?.fields.get(variant.as_str()) else {
                return Ok(None);
            };
            value = fields.get(slot.index).ok_or(NO_ORIGIN)?;
            ty = slot.ty;
        }
        Ok(Some((value, ty)))
    }

    fn select(&mut self, parent: Prefix, shape: &Shape<'a>, variant: &str) -> State<'a> {
        let Some(field) = shape.fields.get(variant) else {
            return State::Missing;
        };
        let selected = self.selections.len();
        self.selections.push(Selection {
            parent,
            datatype: &shape.declaration.name,
            variant: &shape.declaration.variants[field.variant].name,
            index: field.index,
            ty: field.ty,
        });
        State::Selected(Some(selected))
    }

    /// A nested test and the final payload must read the same prefix
    /// that the earlier tag tests selected. A different local, variant
    /// or field cannot change the origin of an already open loan.
    fn check_input(
        &mut self,
        mut value: &'a E,
        origin: &MirLocalId,
        mut prefix: Prefix,
    ) -> Result<(), String> {
        let mut copies = Vec::new();
        loop {
            match reborrowed(value) {
                E::Local { name } if name == origin && prefix.is_none() => break,
                E::Local { name } => {
                    if let Some(&known) = self.prefixes.get(name) {
                        if known != prefix {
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
                    copies.push((name, prefix));
                    value = rhs;
                }
                E::EnumField {
                    base,
                    name,
                    variant,
                    index,
                } => {
                    let selection = &self.selections[prefix.ok_or(NO_ORIGIN)?];
                    if name != selection.datatype
                        || variant != selection.variant
                        || *index != selection.index
                    {
                        return Err(NO_ORIGIN.into());
                    }
                    prefix = selection.parent;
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

#[derive(Clone, Copy, Eq, PartialEq)]
enum State<'a> {
    Selected(Prefix),
    Missing,
    Written(&'a MirLocalId),
}

pub(super) fn opening<'a>(
    mir: &'a MirBody,
    functions: &BTreeMap<&'a str, &'a Function>,
    shapes: &Shapes<'a>,
    (start, result, result_type): (usize, &MirLocalId, &Type),
    definitions: &BTreeMap<&'a MirLocalId, Option<Definition<'a>>>,
    borrowed: &BTreeSet<&'a MirLocalId>,
) -> Result<(usize, BTreeSet<MirLocalId>), String> {
    let mut trace = Trace {
        definitions,
        borrowed,
        prefixes: BTreeMap::new(),
        values: BTreeMap::new(),
        selections: Vec::new(),
    };
    let mut block = start;
    if borrowed.contains(result) {
        return Err(NO_ORIGIN.into());
    }
    // A single opening must dominate the tag test and every return.
    let mut before = BTreeSet::new();
    let mut last = None;
    let origin = loop {
        work(1);
        if !before.insert(block) {
            return Err(NO_ORIGIN.into());
        }
        match &mir.blocks.get(block).ok_or(NO_ORIGIN)?.terminator {
            T::Goto { target } => block = *target,
            T::Call {
                target,
                destination,
                function: MirCallee::Direct(callee),
                ..
            } => {
                if destination.as_ref() == Some(result) {
                    // Each arm assigns the same return place. A direct
                    // call transfers its result intact along plain exits.
                    if &functions.get(callee.as_str()).ok_or(NO_ORIGIN)?.return_type != result_type
                    {
                        return Err(NO_ORIGIN.into());
                    }
                    let mut exit = *target;
                    while before.insert(exit) {
                        work(1);
                        let node = mir.blocks.get(exit).ok_or(NO_ORIGIN)?;
                        if node.statements.iter().any(|s| {
                            !matches!(
                                s,
                                S::Site { .. } | S::BeginStorage { .. } | S::EndStorage { .. }
                            )
                        }) {
                            return Err(NO_ORIGIN.into());
                        }
                        match &node.terminator {
                            T::Goto { target } => exit = *target,
                            T::Return => return Ok((block, BTreeSet::new())),
                            _ => break,
                        }
                    }
                    return Err(NO_ORIGIN.into());
                }
                last = destination.as_ref();
                block = *target;
            }
            T::Switch { scrutinee, .. } => {
                let E::Local { name } = trace.value(scrutinee)? else {
                    return Err(NO_ORIGIN.into());
                };
                break name;
            }
            T::If { .. } | T::Return => break last.ok_or(NO_ORIGIN)?,
            _ => return Err(NO_ORIGIN.into()),
        }
    };
    if borrowed.contains(origin) {
        return Err(NO_ORIGIN.into());
    }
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
    let input = &callee.return_type;
    if shapes.reference(input)? != shapes.reference(result_type)? {
        return Err(NO_ORIGIN.into());
    }
    use State::*;
    let mut pending = vec![(block, Selected(None))];
    let mut visited = BTreeMap::new();
    // Branches can join at an intermediate enum before another
    // constructor encloses it. At a join every predecessor must have
    // written the same place and already proved its own payload.
    let mut joins = BTreeMap::new();
    for place in &mir.locals {
        work(1);
        if definitions.get(&place.name).is_some_and(Option::is_none)
            && shapes.get(&place.value_type).is_ok()
        {
            joins.insert(&place.name, &place.value_type);
        }
    }
    let mut rebuilt = BTreeSet::new();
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
                && (name == result || joins.contains_key(name))
            {
                if borrowed.contains(name) {
                    return Err(NO_ORIGIN.into());
                }
                let destination = if name == result {
                    result_type
                } else {
                    joins[name]
                };
                if let Written(previous) = state {
                    let stored = joins.get(previous).ok_or(NO_ORIGIN)?;
                    if previous == result || previous == name {
                        return Err(NO_ORIGIN.into());
                    }
                    let (ty, place) = if let Some(id) = local(value) {
                        (destination, id)
                    } else {
                        shapes.enclosed(destination, value)?
                    };
                    if place != previous || ty != *stored {
                        return Err(NO_ORIGIN.into());
                    }
                } else {
                    match (state, trace.payload(shapes, value, destination)?) {
                        (Missing, None) => {}
                        (Selected(prefix), Some((field, ty)))
                            if ty == prefix.map_or(input, |id| trace.selections[id].ty) =>
                        {
                            trace.check_input(field, origin, prefix)?;
                            forwarded = true;
                        }
                        _ => return Err(NO_ORIGIN.into()),
                    }
                }
                rebuilt.insert(name.clone());
                state = Written(name);
            }
        }
        match &node.terminator {
            T::Switch {
                scrutinee,
                cases,
                otherwise,
            } => {
                let Selected(prefix) = state else {
                    return Err(NO_ORIGIN.into());
                };
                let ty = prefix.map_or(input, |id| trace.selections[id].ty);
                let shape = shapes.get(ty)?;
                trace.check_input(scrutinee, origin, prefix)?;
                let mut tested = BTreeSet::new();
                for case in cases {
                    work(1);
                    let SwitchLabel::Variant { name } = &case.label else {
                        return Err(NO_ORIGIN.into());
                    };
                    if !tested.insert(name.as_str()) {
                        return Err(NO_ORIGIN.into());
                    }
                    pending.push((case.target, trace.select(prefix, shape, name)));
                }
                if let Some(other) = otherwise {
                    // A catch-all can mean a single untested carrying
                    // alternative, or any number of data-only alternatives.
                    let mut remaining = shape.fields.keys().filter(|name| !tested.contains(**name));
                    let default = match remaining.next() {
                        None => Missing,
                        Some(name) if cases.len() + 1 == shape.declaration.variants.len() => {
                            trace.select(prefix, shape, name)
                        }
                        _ => return Err(NO_ORIGIN.into()),
                    };
                    pending.push((*other, default));
                }
            }
            T::If {
                then_target,
                else_target,
                ..
            } => {
                pending.push((*then_target, state));
                pending.push((*else_target, state));
            }
            T::Goto { target } => pending.push((*target, state)),
            T::Return if matches!(state, Written(place) if place == result) => {}
            T::Unreachable | T::Panic { .. } => {}
            _ => return Err(NO_ORIGIN.into()),
        }
    }
    if !forwarded {
        return Err(NO_ORIGIN.into());
    }
    Ok((*opening, rebuilt))
}
