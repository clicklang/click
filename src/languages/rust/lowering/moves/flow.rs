//! Recognize a forest of single-entry, single-exit natural while regions.
//! Collapse inner regions once; reject irreducible cycles and extra exits.
use super::*;

/// Negate a total integer/boolean comparison without hiding its ordering fact.
fn negate_condition(mut condition: E) -> E {
    match condition {
        E::Not { value } => *value,
        E::Boolean { value } => E::Boolean { value: !value },
        E::Binary {
            ref mut operator, ..
        } => {
            *operator = match operator.as_str() {
                "eq" => "ne",
                "ne" => "eq",
                "lt" => "ge",
                "le" => "gt",
                "gt" => "le",
                "ge" => "lt",
                _ => {
                    return E::Not {
                        value: Box::new(condition),
                    };
                }
            }
            .into();
            condition
        }
        other => E::Not {
            value: Box::new(other),
        },
    }
}

/// Interpret the header in assignment order. Admit only total scalar copies,
/// comparisons, negation, and shared slice pointer/length metadata copies.
/// SymbolicMemory reads, arithmetic, ordinary calls, and ownership events stay excluded.
/// Bound substitution growth rather than expanding a shared expression DAG
/// exponentially. The fixed bound makes work linear in header size.
fn header_condition(
    mir: &MirBody,
    headers: &[usize],
    condition: &E,
    scalar_names: &BTreeSet<MirLocalId>,
    metadata_names: &BTreeSet<MirLocalId>,
) -> Result<E, String> {
    let scalar = |name: &MirLocalId| scalar_names.contains(name) || metadata_names.contains(name);
    fn substitute(
        value: &E,
        definitions: &BTreeMap<MirLocalId, E>,
        scalar: &impl Fn(&MirLocalId) -> bool,
        remaining: &mut usize,
    ) -> Result<E, String> {
        if *remaining == 0 {
            return Err("MIR while guard exceeds the 256-node scalar expression bound".into());
        }
        *remaining -= 1;
        Ok(match value {
            E::Local { name } if scalar(name) => {
                if let Some(definition) = definitions.get(name) {
                    // Definitions already denote entry values. Recurse only to
                    // check/copy their size, never substitute them a second time.
                    substitute(definition, &BTreeMap::new(), scalar, remaining)?
                } else {
                    value.clone()
                }
            }
            E::SliceLength { slice } => E::SliceLength {
                slice: Box::new(substitute(slice, definitions, scalar, remaining)?),
            },
        E::Borrow { place, value_type } if value_type.is_shared_slice() =>
            substitute(place, definitions, scalar, remaining)?,
            E::ChunkHasNext { .. }
            | E::SharedArrayHasNext { .. }
            | E::RangeBound { .. } | E::RangeHasNext { .. }
            // The enum a header's call returns, read after the call.
            | E::VariantIs { .. }
            | E::Integer { .. }
            | E::UnsignedInteger { .. }
            | E::SignedInteger { .. }
            | E::Boolean { .. } => value.clone(),
            E::Not { value } => {
                negate_condition(substitute(value, definitions, scalar, remaining)?)
            }
            E::Binary {
                operator,
                left_type,
                right_type,
                left,
                right,
            } if matches!(operator.as_str(), "eq" | "ne" | "lt" | "le" | "gt" | "ge") => {
                E::Binary {
                    operator: operator.clone(),
                    left_type: left_type.clone(),
                    right_type: right_type.clone(),
                    left: Box::new(substitute(left, definitions, scalar, remaining)?),
                    right: Box::new(substitute(right, definitions, scalar, remaining)?),
                }
            }
            _ => return Err("MIR while header requires pure scalar copies and comparisons".into()),
        })
    }
    let mut definitions = BTreeMap::new();
    for statement in headers
        .iter()
        .flat_map(|header| &mir.blocks[*header].statements)
    {
        match statement {
            S::Assign {
                target: E::Local { name },
                value,
            } if scalar(name) => {
                let expanded = substitute(value, &definitions, &scalar, &mut 256)?;
                definitions.insert(name.clone(), expanded);
            }
            S::EndStorage { local } if scalar(local) => {}
            S::Site { .. } => {}
            _ => return Err("MIR while header requires pure scalar copies and comparisons".into()),
        }
    }
    substitute(condition, &definitions, &scalar, &mut 256)
}

pub(super) struct While {
    pub headers: Vec<usize>,
    pub test: usize,
    pub body: usize,
    /// Where the code after the loop resumes.
    pub exit: usize,
    /// The test's exit. Without a `break` it is `exit`; with one, it starts
    /// the straight blocks the test's exit runs to `exit`.
    pub after: usize,
    /// The guard. Over the values before the header's assignments when the
    /// lowered loop tests it first; over the values after them when `breaks`
    /// or `header_calls`, whose lowered test follows the header.
    pub condition: E,
    /// Whether some body edge leaves the loop other than through the test,
    /// as a `break` does.
    pub breaks: bool,
    /// Whether the header calls a function before its test, as a `for` loop
    /// over a crate's own iterator calls its `next`. Its test then reads the
    /// call's result, so the header runs once at the top of each pass.
    pub header_calls: bool,
    /// Where a labeled `break` or `continue` from the body resumes in an
    /// enclosing loop: that loop's exit or header.
    pub escapes: Vec<usize>,
}
pub(super) struct Flow {
    pub order: Vec<usize>,
    pub joins: Vec<usize>,
    /// The blocks that run straight to the function's `Return` without
    /// branching, as a `?`'s `return None` does. Each arm that reaches one
    /// ends in it, as a C early `return` would, so it may be lowered in more
    /// than one arm; the paths through it are the executor's anyway.
    pub exit_tails: Vec<bool>,
    pub loops: BTreeMap<usize, While>,
}
impl Flow {
    pub fn analyze(function: &Function, mir: &MirBody) -> Result<Self, String> {
        let exit = mir.blocks.len();
        let mut order = Vec::new();
        let mut colors = vec![0_u8; exit];
        if exit == 0 {
            return Err("invalid MIR entry".into());
        }
        let mut stack = vec![(0, 0)];
        let scalar_names = function
            .parameters
            .iter()
            .chain(&mir.locals)
            .filter(|p| p.value_type.is_scalar())
            .map(|p| p.name.clone())
            .collect();
        let metadata_names = function
            .parameters
            .iter()
            .chain(&mir.locals)
            // A slice's length is fixed whatever its mutability, so a
            // guard may read it from either.
            .filter(|p| p.value_type.as_slice_ref().is_some())
            .map(|p| p.name.clone())
            .collect();
        let mut latches: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        colors[0] = 1;
        while let Some((block, next)) = stack.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let targets = successors(&mir.blocks[block].terminator, exit);
            if next == targets.len() {
                colors[block] = 2;
                order.push(block);
                continue;
            }
            stack.push((block, next + 1));
            let target = targets[next];
            if target == exit
                && matches!(
                    mir.blocks[block].terminator,
                    T::Return | T::ReturnValue { .. } | T::Unreachable | T::Panic { .. }
                )
            {
                continue;
            }
            if target >= exit {
                return Err("invalid MIR successor".into());
            }
            match colors[target] {
                1 => latches.entry(target).or_default().push(block),
                0 => {
                    colors[target] = 1;
                    stack.push((target, 0));
                }
                _ => (),
            }
        }
        // The blocks that run straight to the function's `Return`, as a
        // `return` does. Postorder visits a block's forward successors first.
        let mut exit_tails = vec![false; exit];
        for &block in &order {
            exit_tails[block] = match &mir.blocks[block].terminator {
                T::Return | T::ReturnValue { .. } => true,
                T::Goto { target }
                | T::Drop { target, .. }
                | T::Call { target, .. }
                | T::DropValue { target, .. } => *target < exit && exit_tails[*target],
                _ => false,
            };
        }
        let mut predecessors = vec![Vec::new(); exit];
        for &block in &order {
            for target in successors(&mir.blocks[block].terminator, exit) {
                if target < exit {
                    predecessors[target].push(block);
                }
            }
        }
        // Process inner headers first in DFS postorder. Union-find represents
        // an already validated inner region by its header, so outer regions
        // visit immediate children rather than rescanning all descendant blocks.
        fn root(parents: &mut [usize], mut node: usize) -> usize {
            let start = node;
            while parents[node] != node {
                crate::instrumentation::record_deterministic_work(1);
                node = parents[node];
            }
            let result = node;
            node = start;
            while parents[node] != node {
                let next = parents[node];
                parents[node] = result;
                node = next;
            }
            result
        }
        let mut owners = vec![None; exit];
        // The header of the loop whose exit chains a block lies on.
        let mut exit_owners: Vec<Option<usize>> = vec![None; exit];
        let mut parents = (0..exit).collect::<Vec<_>>();
        let mut membership = vec![None; exit];
        let mut loops: BTreeMap<usize, While> = BTreeMap::new();
        for &header in &order {
            let Some(tails) = latches.remove(&header) else {
                continue;
            };
            let mut members = Vec::new();
            let mut pending = tails;
            pending.push(header);
            while let Some(raw) = pending.pop() {
                crate::instrumentation::record_deterministic_work(1);
                let block = root(&mut parents, raw);
                if membership[block] == Some(header) {
                    continue;
                }
                membership[block] = Some(header);
                members.push(block);
                if block != header {
                    pending.extend(&predecessors[block]);
                }
            }
            if membership[root(&mut parents, 0)] == Some(header) && header != 0 {
                return Err("MIR loop has an entry bypassing its header".into());
            }
            // A natural header may be a straight-line chain ending at its
            // test, e.g. compiler-resolved slice metadata followed by a
            // comparison. Every continuation must have exactly its preceding
            // header block as predecessor; never absorb a shared join, nested
            // loop, effectful terminator, or another loop entry.
            let mut headers = vec![header];
            let mut test = header;
            // The call steps the header makes before its test.
            let mut header_steps = Vec::new();
            while let T::Goto { target } | T::Call { target, .. } = mir.blocks[test].terminator {
                crate::instrumentation::record_deterministic_work(1);
                if let T::Call {
                    result,
                    destination,
                    ..
                } = &mir.blocks[test].terminator
                {
                    header_steps.push((*result, destination.as_ref()));
                }
                if target >= exit
                    || target == header
                    || predecessors[target].as_slice() != [test]
                    || membership[target] != Some(header)
                    || loops.contains_key(&target)
                {
                    return Err("MIR loop requires a conditional while header with single-entry continuations".into());
                }
                headers.push(target);
                test = target;
            }
            // A borrowed result keeps its local for the expiry call. Its
            // two-way enum dispatch can serve directly as the loop test.
            let dispatch;
            let (condition, then_target, else_target) = match &mir.blocks[test].terminator {
                T::If {
                    condition,
                    then_target,
                    else_target,
                } => (condition, *then_target, *else_target),
                T::Switch {
                    scrutinee: value @ E::Local { .. },
                    cases,
                    otherwise: None,
                } if !header_steps.is_empty() && cases.len() == 2 => {
                    let crate::languages::rust::schema::SwitchLabel::Variant { name } =
                        &cases[0].label
                    else {
                        return Err("MIR loop requires an enum dispatch".into());
                    };
                    dispatch = E::VariantIs {
                        value: Box::new(value.clone()),
                        variant: name.clone(),
                    };
                    (&dispatch, cases[0].target, cases[1].target)
                }
                _ => return Err("MIR loop requires a conditional while header".into()),
            };
            let header_calls = !header_steps.is_empty();
            if header_calls {
                let valid = match (header_steps.as_slice(), condition) {
                    ([(Some(step), None)], E::VariantIs { value, .. }) => {
                        matches!(value.as_ref(), E::CallResult { call, keeps: true, .. } if call == step)
                    }
                    ([(None, Some(local))], E::VariantIs { value, .. }) => {
                        matches!(value.as_ref(), E::Local { name } if name == *local)
                    }
                    _ => false,
                };
                if !valid {
                    return Err("MIR loop requires a conditional while header".into());
                }
            }
            let body_on_true = membership[root(&mut parents, then_target)] == Some(header);
            if body_on_true == (membership[root(&mut parents, else_target)] == Some(header)) {
                return Err("MIR while header requires one body and one exit".into());
            }
            let (body, after) = if body_on_true {
                (then_target, else_target)
            } else {
                (else_target, then_target)
            };
            // An edge from the body to a block outside the loop is a
            // `break`.
            let mut break_targets = Vec::new();
            for &block in &members {
                if block == header || block == test {
                    continue;
                }
                for &predecessor in &predecessors[block] {
                    crate::instrumentation::record_deterministic_work(1);
                    if membership[root(&mut parents, predecessor)] != Some(header) {
                        return Err("MIR loop has an entry bypassing its header".into());
                    }
                }
                // An inner loop leaves through its exit, and through each
                // labeled `break` or `continue` that names this loop.
                let targets = if let Some(inner) = loops.get(&block) {
                    std::iter::once(inner.exit)
                        .chain(inner.escapes.iter().copied())
                        .collect()
                } else {
                    successors(&mir.blocks[block].terminator, exit)
                };
                for target in targets {
                    crate::instrumentation::record_deterministic_work(1);
                    if target == exit {
                        return Err("MIR while body has an unsupported extra exit".into());
                    }
                    if loops
                        .get(&block)
                        .is_some_and(|inner| inner.escapes.contains(&target))
                        && membership[root(&mut parents, target)] == Some(header)
                        && target != header
                    {
                        return Err("MIR labeled break enters the middle of a loop".into());
                    }
                    if membership[root(&mut parents, target)] != Some(header) {
                        break_targets.push(target);
                    }
                }
            }
            // The test's exit and every `break` each run a single-entry
            // chain of straight blocks to one join, where the code after the
            // loop resumes. Each chain is lowered on its own path, ending in
            // a C `break`.
            let chain = |start: usize| -> Result<(Vec<usize>, usize), String> {
                let mut blocks = Vec::new();
                let mut block = start;
                loop {
                    crate::instrumentation::record_deterministic_work(1);
                    if predecessors[block].len() != 1 || loops.contains_key(&block) {
                        return Ok((blocks, block));
                    }
                    blocks.push(block);
                    let T::Goto { target } = mir.blocks[block].terminator else {
                        return Err("MIR while exit requires straight blocks to one join".into());
                    };
                    if target >= exit {
                        return Err("MIR while exit requires straight blocks to one join".into());
                    }
                    block = target;
                }
            };
            // An early `return` from the body runs its own tail to the
            // function's exit, as a C `return` does; only a tail that joins
            // the test's exit is a `break` to it.
            let after_chain = chain(after);
            break_targets.retain(|&target| {
                !exit_tails[target]
                    || matches!((&after_chain, chain(target)),
                        (Ok((_, join)), Ok((_, end))) if *join == end)
            });
            let breaks = !break_targets.is_empty();
            let mut escapes = Vec::new();
            let (join, chains) = if !breaks {
                (after, Vec::new())
            } else {
                let (mut chains, join) = after_chain?;
                for target in break_targets {
                    let (blocks, end) = chain(target)?;
                    // A chain to another join leaves an enclosing loop too:
                    // a labeled `break` to its exit or a labeled `continue`
                    // to its header, which that loop checks.
                    if end != join && !escapes.contains(&end) {
                        escapes.push(end);
                    }
                    chains.extend(blocks);
                }
                (join, chains)
            };
            for block in chains {
                if exit_owners[block].replace(header).is_some() {
                    return Err("shared MIR while exit".into());
                }
            }
            for block in members {
                if block != header {
                    owners[block] = Some(header);
                    parents[block] = header;
                }
            }
            // Check the header before lowering MIR storage. An effectful guard
            // can introduce unnamed locals that a supported header never needs.
            let condition = if header_calls {
                condition.clone()
            } else {
                let entry =
                    header_condition(mir, &headers, condition, &scalar_names, &metadata_names)?;
                // A loop left by a `break` tests its guard after the header's
                // assignments, so it reads the values they leave.
                if breaks { condition.clone() } else { entry }
            };
            let condition = if body_on_true {
                condition
            } else {
                negate_condition(condition)
            };
            loops.insert(
                header,
                While {
                    headers,
                    test,
                    body,
                    exit: join,
                    after,
                    condition,
                    breaks,
                    header_calls,
                    escapes,
                },
            );
        }
        // Collapse each header to its false successor, and each body backedge
        // to a synthetic region exit. The result is a DAG. Every original
        // block remains available and is emitted once by its owning region.
        let graph = mir
            .blocks
            .iter()
            .enumerate()
            .map(|(block, b)| {
                let targets = if let Some(loop_) = loops.get(&block) {
                    vec![loop_.exit]
                } else {
                    successors(&b.terminator, exit)
                };
                targets
                    .into_iter()
                    .map(|target| {
                        // A `break`, or the end of an exit chain, leaves
                        // the loop's region.
                        let breaks = owners[block].or(exit_owners[block]).is_some_and(|header| {
                            let loop_ = &loops[&header];
                            loop_.breaks
                                && (loop_.exit == target || loop_.escapes.contains(&target))
                                && loop_.test != block
                        });
                        if owners[block] == Some(target) || breaks {
                            exit
                        } else {
                            target
                        }
                    })
                    .collect()
            })
            .collect::<Vec<_>>();
        let joins = graph_postdominators(&graph, &order);
        Ok(Self {
            order,
            joins,
            exit_tails,
            loops,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::languages::rust::schema::{MirBlock, Place, Span};

    fn function(blocks: Vec<MirBlock>) -> Function {
        let span = Span { line: 1, column: 1 };
        crate::languages::rust::test_support::mir_function(
            "flow",
            vec![],
            vec![Place {
                name: "marker".into(),
                value_type: Type::I32,
                span,
            }],
            blocks,
        )
    }
    fn block(terminator: T) -> MirBlock {
        MirBlock {
            terminator_site: None,
            statements: vec![],
            terminator,
        }
    }
    fn branch(yes: usize, no: usize) -> T {
        T::If {
            condition: E::Boolean { value: false },
            then_target: yes,
            else_target: no,
        }
    }

    #[test]
    fn split_while_headers_reject_calls_and_shared_entries() {
        for blocks in [
            vec![
                block(T::Call {
                    function: "guard".into(),
                    arguments: vec![],
                    owned_arguments: vec![],
                    destination: Some("marker".into()),
                    target: 1,
                    result: None,
                }),
                block(branch(2, 3)),
                block(T::Goto { target: 0 }),
                block(T::Return),
            ],
            // A call step whose result the test does not read.
            vec![
                block(T::Call {
                    function: "guard".into(),
                    arguments: vec![],
                    owned_arguments: vec![],
                    destination: Some("marker".into()),
                    target: 1,
                    result: Some(0),
                }),
                block(branch(2, 3)),
                block(T::Goto { target: 0 }),
                block(T::Return),
            ],
            vec![
                block(T::Drop {
                    local: "marker".into(),
                    record: "Guard".into(),
                    target: 1,
                }),
                block(branch(2, 3)),
                block(T::Goto { target: 0 }),
                block(T::Return),
            ],
            vec![
                block(branch(1, 2)),
                block(T::Goto { target: 2 }),
                block(branch(3, 4)),
                block(T::Goto { target: 1 }),
                block(T::Return),
            ],
        ] {
            let f = function(blocks);
            assert!(Flow::analyze(&f, f.mir.as_ref().unwrap()).is_err());
        }
    }

    #[test]
    fn split_while_guard_uses_entry_metadata_and_refuses_memory_or_arithmetic() {
        let local = |name: &str| E::Local { name: name.into() };
        let scalar = BTreeSet::from(["i".into(), "size".into(), "test".into()]);
        let metadata = BTreeSet::from(["bytes".into(), "alias".into()]);
        let comparison = |operator: &str| E::Binary {
            operator: operator.into(),
            left_type: Type::Usize,
            right_type: Type::Usize,
            left: Box::new(local("i")),
            right: Box::new(local("size")),
        };
        let mut mir = MirBody {
            object_bindings: Vec::new(),
            return_place: "__rust_mir_0".into(),
            spellings: Default::default(),
            unnamed_locals: Default::default(),
            compound_literals: Default::default(),
            borrowed_scalars: Default::default(),
            locals: vec![],
            blocks: vec![
                MirBlock {
                    terminator_site: None,
                    statements: vec![
                        S::Assign {
                            target: local("alias"),
                            value: E::Borrow {
                                place: Box::new(local("bytes")),
                                value_type: Type::slice_ref(Type::U8, false),
                            },
                        },
                        S::Assign {
                            target: local("size"),
                            value: E::SliceLength {
                                slice: Box::new(local("alias")),
                            },
                        },
                    ],
                    terminator: T::Goto { target: 1 },
                },
                MirBlock {
                    terminator_site: None,
                    statements: vec![
                        S::EndStorage {
                            local: "alias".into(),
                        },
                        S::Assign {
                            target: local("test"),
                            value: E::Not {
                                value: Box::new(comparison("ge")),
                            },
                        },
                    ],
                    terminator: T::Return,
                },
            ],
        };
        let expected = E::Binary {
            operator: "lt".into(),
            left_type: Type::Usize,
            right_type: Type::Usize,
            left: Box::new(local("i")),
            right: Box::new(E::SliceLength {
                slice: Box::new(local("bytes")),
            }),
        };
        assert_eq!(
            serde_json::to_value(
                header_condition(&mir, &[0, 1], &local("test"), &scalar, &metadata).unwrap()
            )
            .unwrap(),
            serde_json::to_value(expected).unwrap()
        );
        for value in [
            comparison("add"),
            E::Deref {
                reference: Box::new(local("bytes")),
                value_type: Type::I32,
            },
            E::Borrow {
                place: Box::new(local("i")),
                value_type: Type::Reference {
                    mutable: true,
                    pointee: Box::new(Type::Usize),
                },
            },
        ] {
            mir.blocks[0].statements = vec![S::Assign {
                target: local("size"),
                value,
            }];
            assert!(header_condition(&mir, &[0, 1], &local("test"), &scalar, &metadata).is_err());
        }
    }

    #[test]
    fn mir_while_rejects_extra_exits_and_invalid_entries() {
        for (blocks, expected) in [
            (vec![block(T::Goto { target: 9 })], "invalid MIR successor"),
            (
                vec![block(T::Goto { target: 1 }), block(T::Goto { target: 0 })],
                "conditional while header",
            ),
            // A `break` whose path branches instead of rejoining the test's
            // exit or returning.
            (
                vec![
                    block(branch(1, 3)),
                    block(branch(2, 4)),
                    block(T::Goto { target: 0 }),
                    block(T::Return),
                    block(branch(3, 3)),
                ],
                "straight blocks to one join",
            ),
            (
                vec![
                    block(branch(1, 2)),
                    block(branch(2, 3)),
                    block(T::Goto { target: 1 }),
                    block(T::Return),
                ],
                "entry bypassing",
            ),
        ] {
            let f = function(blocks);
            let error = Flow::analyze(&f, f.mir.as_ref().unwrap())
                .err()
                .expect("reject unsupported graph");
            assert!(error.contains(expected), "{error}");
        }
    }
    #[test]
    fn mir_while_body_edges_to_their_own_return_are_early_returns() {
        // The body leaves for a return of its own, not the test's exit: a
        // C `return` from inside the loop, which is no `break`.
        let f = function(vec![
            block(branch(1, 3)),
            block(branch(2, 4)),
            block(T::Goto { target: 0 }),
            block(T::Return),
            block(T::Return),
        ]);
        let flow = Flow::analyze(&f, f.mir.as_ref().unwrap()).unwrap();
        let loop_ = &flow.loops[&0];
        assert!(!loop_.breaks);
        assert!(flow.exit_tails[4]);
    }
    #[test]
    fn mir_while_body_edges_to_the_exit_join_are_breaks() {
        // The body leaves for the test's exit directly, and through its own
        // straight block to the join after the loop.
        for (blocks, exit) in [
            (
                vec![
                    block(branch(1, 3)),
                    block(branch(2, 3)),
                    block(T::Goto { target: 0 }),
                    block(T::Return),
                ],
                3,
            ),
            (
                vec![
                    block(branch(1, 3)),
                    block(branch(2, 4)),
                    block(T::Goto { target: 0 }),
                    block(T::Goto { target: 5 }),
                    block(T::Goto { target: 5 }),
                    block(T::Return),
                ],
                5,
            ),
        ] {
            let f = function(blocks);
            let flow = Flow::analyze(&f, f.mir.as_ref().unwrap()).unwrap();
            let loop_ = &flow.loops[&0];
            assert!(loop_.breaks);
            assert_eq!((loop_.after, loop_.exit), (3, exit));
        }
        // `while a && b`: the second test's false edge is a `break` to the
        // first test's exit.
        let f = function(vec![
            block(T::Goto { target: 1 }),
            block(branch(2, 4)),
            block(branch(3, 4)),
            block(T::Goto { target: 0 }),
            block(T::Return),
        ]);
        let flow = Flow::analyze(&f, f.mir.as_ref().unwrap()).unwrap();
        let loop_ = &flow.loops[&0];
        assert!(loop_.breaks);
        assert_eq!((loop_.after, loop_.exit), (4, 4));
    }
    #[test]
    fn mir_while_diamonds_and_sequential_loops_have_linear_emitted_size() {
        for count in [8, 32, 128] {
            let mut blocks = Vec::new();
            for i in 0..count {
                let h = 4 * i;
                for terminator in [
                    branch(h + 1, h + 4),
                    branch(h + 2, h + 3),
                    T::Goto { target: h },
                    T::Goto { target: h },
                ] {
                    let mut b = block(terminator);
                    b.statements.push(S::Assign {
                        target: E::Local {
                            name: "marker".into(),
                        },
                        value: E::Integer {
                            value: blocks.len() as i32,
                        },
                    });
                    blocks.push(b);
                }
            }
            blocks.push(block(T::Return));
            let f = function(blocks);
            let flow = Flow::analyze(&f, f.mir.as_ref().unwrap()).unwrap();
            assert_eq!(flow.order.len(), 4 * count + 1);
            assert_eq!(flow.loops.len(), count);
            let export = RustExport {
                schema: 2,
                compiler_commit: String::new(),
                target: String::new(),
                edition: "2024".into(),
                overflow_checks: true,
                panic: "abort".into(),
                mir_opt_level: 0,
                logical_source: "flow.rs".into(),
                records: vec![],
                enums: vec![],
                enum_templates: Default::default(),
                contract_methods: Default::default(),
                value_layouts: vec![],
                functions: vec![f],
            };
            let (functions, _) = super::super::super::lower(&export).unwrap();
            let kernel = functions[0].to_kernel_function();
            let mut pending = vec![kernel.body()];
            let (mut assignments, mut loops) = (0, 0);
            while let Some(s) = pending.pop() {
                match s {
                    ProgramStatement::Seq(statements) => {
                        pending.extend(statements.iter().map(|statement| statement.as_ref()))
                    }
                    ProgramStatement::If {
                        then_branch,
                        else_branch,
                        ..
                    } => pending.extend([then_branch.as_ref(), else_branch.as_ref()]),
                    ProgramStatement::Loop { body, .. } => {
                        loops += 1;
                        pending.push(body);
                    }
                    ProgramStatement::Assign { name, .. } if name.source_name() == "marker" => {
                        assignments += 1
                    }
                    _ => {}
                }
            }
            assert_eq!(loops, count);
            // Three body blocks once; header once in the body and once on exit.
            assert_eq!(assignments, 5 * count);
        }
    }

    #[test]
    fn mir_while_guard_substitution_preserves_order_and_bounds_expression_growth() {
        let local = |name: &str| E::Local { name: name.into() };
        let assign = |name: &str, value: E| S::Assign {
            target: local(name),
            value,
        };
        let comparison = |a: E, b: E| E::Binary {
            operator: "eq".into(),
            left_type: Type::Bool,
            right_type: Type::Bool,
            left: Box::new(a),
            right: Box::new(b),
        };
        let names = ["i", "m", "b"]
            .into_iter()
            .map(MirLocalId::from)
            .collect::<BTreeSet<_>>();
        let mut mir = MirBody {
            object_bindings: Vec::new(),
            return_place: "__rust_mir_0".into(),
            spellings: Default::default(),
            unnamed_locals: Default::default(),
            compound_literals: Default::default(),
            borrowed_scalars: Default::default(),
            locals: vec![],
            blocks: vec![MirBlock {
                terminator_site: None,
                statements: vec![
                    assign("m", local("i")),
                    assign("i", E::Integer { value: 5 }),
                    assign("b", comparison(local("m"), local("i"))),
                ],
                terminator: T::Return,
            }],
        };
        let guard = header_condition(&mir, &[0], &local("b"), &names, &BTreeSet::new()).unwrap();
        let expected = comparison(local("i"), E::Integer { value: 5 });
        assert_eq!(
            serde_json::to_value(guard).unwrap(),
            serde_json::to_value(expected).unwrap()
        );
        let mut names = BTreeSet::from(["t0".into()]);
        mir.blocks[0].statements.clear();
        for i in 1..20 {
            names.insert(MirLocalId::from(format!("t{i}")));
            let previous = local(&format!("t{}", i - 1));
            mir.blocks[0].statements.push(assign(
                &format!("t{i}"),
                comparison(previous.clone(), previous),
            ));
        }
        assert!(
            header_condition(&mir, &[0], &local("t19"), &names, &BTreeSet::new())
                .unwrap_err()
                .contains("256-node")
        );
        mir.blocks[0].statements = vec![S::Assign {
            target: local("i"),
            value: E::Deref {
                reference: Box::new(local("m")),
                value_type: Type::I32,
            },
        }];
        assert!(
            header_condition(
                &mir,
                &[0],
                &local("i"),
                &BTreeSet::from(["i".into(), "m".into()]),
                &BTreeSet::new()
            )
            .is_err()
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../../scaling_tests/languages/rust/lowering/moves/flow/tests.rs");
    }
}
