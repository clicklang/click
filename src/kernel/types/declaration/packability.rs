//! Least fixed point of stored type parameters. A field like Pair<T,
//! Phantom<U>> creates dependencies only at the positions its constructors
//! actually store. Every field slot becomes live at most once and every
//! application subscribes once per argument, even in a recursive group.
use super::{Declaration, Operation, record_deterministic_work};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Need {
    Field(usize),
    Parameter(usize),
    Ineligible,
}

#[derive(Default)]
struct Dependents {
    ready: bool,
    pending: Vec<(usize, Need)>,
}

impl Dependents {
    fn subscribe(&mut self, work: &mut Vec<(usize, Need)>, next: (usize, Need)) {
        record_deterministic_work(1);
        if self.ready {
            work.push(next);
        } else {
            self.pending.push(next);
        }
    }

    fn publish(&mut self, work: &mut Vec<(usize, Need)>) {
        self.ready = true;
        work.append(&mut self.pending);
    }
}

pub(super) fn summarize(declarations: &mut BTreeMap<String, Declaration>) {
    let indices: BTreeMap<_, _> = declarations
        .keys()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    let schemas: Vec<_> = declarations.values().collect();
    let mut work = Vec::new();
    let mut visited = Vec::new();
    let mut invalid = Vec::new();
    let mut positions = Vec::new();
    for (id, schema) in schemas.iter().enumerate() {
        visited.push(vec![false; schema.nodes.len()]);
        invalid.push(Dependents::default());
        positions.push(
            schema
                .parameters
                .iter()
                .map(|_| Dependents::default())
                .collect::<Vec<_>>(),
        );
        if schema.packable.is_none() {
            work.push((id, Need::Ineligible));
        } else if let Some(constructors) = &schema.variants {
            for variant in constructors {
                work.extend(variant.fields.iter().map(|&f| (id, Need::Field(f))));
            }
        }
    }
    while let Some((id, need)) = work.pop() {
        record_deterministic_work(1);
        match need {
            Need::Parameter(i) => positions[id][i].publish(&mut work),
            Need::Ineligible => invalid[id].publish(&mut work),
            Need::Field(slot) => {
                if std::mem::replace(&mut visited[id][slot], true) {
                    continue;
                }
                match &schemas[id].nodes[slot] {
                    Operation::Argument(i) => work.push((id, Need::Parameter(*i))),
                    Operation::Apply { name, children, .. } => {
                        let target = indices[name.as_str()];
                        invalid[target].subscribe(&mut work, (id, Need::Ineligible));
                        for (position, &slot) in positions[target].iter_mut().zip(children) {
                            position.subscribe(&mut work, (id, Need::Field(slot)));
                        }
                    }
                    // Program fields were checked at formation. A pointer
                    // stores an identity, never a value of its pointee.
                    Operation::Fixed(_) | Operation::Declarator { .. } => {}
                }
            }
        }
    }
    for (id, schema) in declarations.values_mut().enumerate() {
        schema.packable = (!invalid[id].ready).then(|| {
            positions[id]
                .iter()
                .enumerate()
                .filter_map(|(i, slot)| slot.ready.then_some(i))
                .collect()
        });
    }
}
