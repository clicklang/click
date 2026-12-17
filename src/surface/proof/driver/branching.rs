//! A split retains evidence from every arm, including arms which left the
//! enclosing proof. Only continuing states are arguments to the join.
use crate::surface::ClickError;

/// Pending lexical continuations, shared by all arms at a split. Each
/// boundary borrows its parent, so entering a scope is constant work.
pub(in crate::surface::proof) struct ContinuationStack<'s, B, K> {
    next: &'s K,
    parent: Option<(&'s B, &'s Self)>,
}

impl<'s, B, K> ContinuationStack<'s, B, K> {
    pub(in crate::surface::proof) fn outer(next: &'s K) -> Self {
        Self { next, parent: None }
    }

    pub(in crate::surface::proof) fn push(&'s self, boundary: &'s B, next: &'s K) -> Self {
        Self {
            next,
            parent: Some((boundary, self)),
        }
    }

    /// A private departure crosses every boundary without running suffixes.
    pub(in crate::surface::proof) fn depart<S, X>(
        &'s self,
        boundary: &'s B,
        mut state: S,
        mut restore: impl FnMut(S, &B) -> Result<S, X>,
    ) -> Result<S, X> {
        let mut pending = Some((boundary, self));
        while let Some((boundary, stack)) = pending {
            state = restore(state, boundary)?;
            pending = stack.parent;
        }
        Ok(state)
    }

    /// A live path resumes locally before crossing each boundary. A nested
    /// split can take the remaining stack, so its caller cannot run it again.
    pub(in crate::surface::proof) fn resume<S, X>(
        &'s self,
        boundary: &'s B,
        state: S,
        local: &K,
        mut restore: impl FnMut(S, &B) -> Result<S, X>,
        mut run: impl FnMut(S, &K, &mut Option<(&'s B, &'s Self)>) -> Result<S, X>,
    ) -> Result<S, X> {
        let mut pending = Some((boundary, self));
        let mut state = run(state, local, &mut pending)?;
        while let Some((boundary, stack)) = pending {
            state = restore(state, boundary)?;
            pending = stack.parent;
            state = run(state, stack.next, &mut pending)?;
        }
        Ok(state)
    }
}

pub(in crate::surface::proof) struct ArmResult<S, E> {
    pub(in crate::surface::proof) continuation: Option<S>,
    pub(in crate::surface::proof) evidence: E,
    pub(in crate::surface::proof) departures: Departures,
}

#[derive(Clone, Copy, Default)]
pub(in crate::surface::proof) struct Departures {
    pub(in crate::surface::proof) finished: bool,
    pub(in crate::surface::proof) refuted: bool,
}

impl std::ops::BitOrAssign for Departures {
    fn bitor_assign(&mut self, other: Self) {
        self.finished |= other.finished;
        self.refuted |= other.refuted;
    }
}

impl<S, E> ArmResult<S, E> {
    pub(in crate::surface::proof) fn continuing(state: S, evidence: E) -> Self {
        Self {
            continuation: Some(state),
            evidence,
            departures: Departures::default(),
        }
    }

    pub(in crate::surface::proof) fn after(mut self, earlier: Departures) -> Self {
        self.departures |= earlier;
        self
    }

    pub(in crate::surface::proof) fn finish(mut self) -> Self {
        self.departures.finished |= self.continuation.take().is_some();
        self
    }

    pub(in crate::surface::proof) fn refute(mut self) -> Self {
        self.departures.refuted |= self.continuation.take().is_some();
        self
    }

    /// Transform only a live continuation. A terminal result still carries
    /// its evidence and the kinds of departure observed below it.
    pub(in crate::surface::proof) fn try_map_state<T>(
        self,
        f: impl FnOnce(S) -> Result<T, ClickError>,
    ) -> Result<ArmResult<T, E>, ClickError> {
        Ok(ArmResult {
            continuation: self.continuation.map(f).transpose()?,
            evidence: self.evidence,
            departures: self.departures,
        })
    }

    pub(in crate::surface::proof) fn map<T>(self, f: impl FnOnce(E) -> T) -> ArmResult<S, T> {
        ArmResult {
            continuation: self.continuation,
            evidence: f(self.evidence),
            departures: self.departures,
        }
    }
}

/// The caller supplies the checked partition and context-specific operations.
/// A nested split may contribute both a continuing state and private leaves.
pub(in crate::surface::proof) fn interpret_arms<A, S, E>(
    arms: impl IntoIterator<Item = A>,
    check: impl FnMut(A) -> Result<ArmResult<S, E>, ClickError>,
    join: impl FnMut(S, S) -> Result<S, ClickError>,
) -> Result<ArmResult<S, Vec<E>>, ClickError> {
    try_interpret_arms(arms, check, join)
}

/// Execution can decline a proof shape as well as reject an invalid proof.
/// Either stops the traversal immediately, without manufacturing an arm.
pub(in crate::surface::proof) fn try_interpret_arms<A, S, E, X>(
    arms: impl IntoIterator<Item = A>,
    check: impl FnMut(A) -> Result<ArmResult<S, E>, X>,
    mut join: impl FnMut(S, S) -> Result<S, X>,
) -> Result<ArmResult<S, Vec<E>>, X> {
    fold_arms(arms, check, |previous, state| match previous {
        Some(previous) => join(previous, state),
        None => Ok(state),
    })
}

/// A two-way execution fork retains both certificates on one cursor.
/// An infeasible edge contributes no departure. Only a checked departure
/// transfers the suffix to the other edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::surface::proof) enum PairRoute {
    Join,
    Resume(bool),
    Complete { all_refuted: bool },
}

pub(in crate::surface::proof) enum Survivors<S> {
    One(S),
    Both(S, S),
}

/// Retain each live frontier until the owner can check its join interface.
/// Infeasible arms have neither a continuation nor a checked departure.
pub(in crate::surface::proof) fn interpret_binary<A, S, X>(
    [first, second]: [A; 2],
    mut check: impl FnMut(bool, A) -> Result<Option<ArmResult<S, ()>>, X>,
) -> Result<ArmResult<Survivors<S>, ()>, X> {
    fold_arms(
        [(true, first), (false, second)],
        |(side, arm)| {
            Ok::<_, X>(check(side, arm)?.unwrap_or(ArmResult {
                continuation: None,
                evidence: (),
                departures: Departures::default(),
            }))
        },
        |previous, state| {
            Ok(match previous {
                None => Survivors::One(state),
                Some(Survivors::One(first)) => Survivors::Both(first, state),
                Some(Survivors::Both(..)) => unreachable!("binary split"),
            })
        },
    )
    .map(|result| result.map(|_| ()))
}

pub(in crate::surface::proof) fn interpret_pair<A, X>(
    arms: [A; 2],
    mut check: impl FnMut(bool, A) -> Result<Option<ArmResult<(), ()>>, X>,
) -> Result<PairRoute, X> {
    let mut whole_arm_left = false;
    let result = interpret_binary(arms, |side, arm| {
        let Some(checked) = check(side, arm)? else {
            return Ok::<_, X>(None);
        };
        // A nested split can retain private exits and still rejoin.
        whole_arm_left |= checked.continuation.is_none();
        Ok(Some(ArmResult {
            continuation: checked.continuation.map(|()| side),
            evidence: (),
            departures: checked.departures,
        }))
    })?;
    Ok(match result.continuation {
        None => PairRoute::Complete {
            all_refuted: !result.departures.finished,
        },
        Some(Survivors::One(side)) if whole_arm_left => PairRoute::Resume(side),
        Some(_) => PairRoute::Join,
    })
}

/// A wide split needs the whole surviving set for a balanced join. Only a
/// mixed split owns the shared suffix inside the split certificate.
pub(in crate::surface::proof) enum Partition<S> {
    Continue(Vec<S>),
    Complete(Vec<S>),
    Mixed { live: Vec<S>, finished: Vec<S> },
}

pub(in crate::surface::proof) fn interpret_partition<A, S, X>(
    arms: impl IntoIterator<Item = A>,
    mut check: impl FnMut(A) -> Result<Option<S>, X>,
    is_finished: impl Fn(&S) -> bool,
) -> Result<Partition<S>, X> {
    // An excluded arm has checked coverage but no outcome. A finished arm
    // contributes its outcome to the certificate and leaves the live join.
    let mut finished = Vec::new();
    let result = fold_arms(
        arms,
        |arm| {
            Ok::<_, X>(match check(arm)? {
                None => ArmResult {
                    continuation: None,
                    evidence: (),
                    departures: Departures {
                        refuted: true,
                        ..Departures::default()
                    },
                },
                Some(state) if is_finished(&state) => {
                    finished.push(state);
                    ArmResult {
                        continuation: None,
                        evidence: (),
                        departures: Departures {
                            finished: true,
                            ..Departures::default()
                        },
                    }
                }
                Some(state) => ArmResult::continuing(state, ()),
            })
        },
        |previous: Option<Vec<S>>, state| {
            let mut live = previous.unwrap_or_default();
            live.push(state);
            Ok(live)
        },
    )?;
    Ok(match result.continuation {
        None => Partition::Complete(finished),
        Some(live) if finished.is_empty() => Partition::Continue(live),
        Some(live) => Partition::Mixed { live, finished },
    })
}

fn fold_arms<A, S, T, E, X>(
    arms: impl IntoIterator<Item = A>,
    mut check: impl FnMut(A) -> Result<ArmResult<S, E>, X>,
    mut include: impl FnMut(Option<T>, S) -> Result<T, X>,
) -> Result<ArmResult<T, Vec<E>>, X> {
    let mut continuation = None;
    let mut evidence = Vec::new();
    let mut departures = Departures::default();
    for arm in arms {
        let checked = check(arm)?;
        evidence.push(checked.evidence);
        departures |= checked.departures;
        if let Some(state) = checked.continuation {
            continuation = Some(include(continuation, state)?);
        }
    }
    Ok(ArmResult {
        continuation,
        evidence,
        departures,
    })
}

/// Consume each operation once, including the one that ends the block.
/// A nested fork may have private exits and still supply a continuation.
/// Do not even request the next operation once the last path has left.
pub(in crate::surface::proof) fn try_interpret_sequence<S, T, E, X>(
    mut state: S,
    mut evidence: E,
    mut next: impl FnMut(&mut S) -> Option<T>,
    mut advance: impl FnMut(S, E, T) -> Result<ArmResult<S, E>, X>,
) -> Result<ArmResult<S, E>, X> {
    let mut departures = Departures::default();
    while let Some(step) = next(&mut state) {
        let checked = advance(state, evidence, step)?;
        let Some(next) = checked.continuation else {
            return Ok(checked.after(departures));
        };
        departures |= checked.departures;
        evidence = checked.evidence;
        state = next;
    }
    Ok(ArmResult {
        continuation: Some(state),
        departures,
        evidence,
    })
}

/// A fixed sequence takes the next operation from its source iterator.
pub(in crate::surface::proof) fn interpret_sequence_with_evidence<S, T, E>(
    state: S,
    evidence: E,
    steps: impl IntoIterator<Item = T>,
    advance: impl FnMut(S, E, T) -> Result<ArmResult<S, E>, ClickError>,
) -> Result<ArmResult<S, E>, ClickError> {
    let mut steps = steps.into_iter();
    try_interpret_sequence(state, evidence, |_| steps.next(), advance)
}

/// Independent step certificates accumulate in source order. Drivers that
/// extend one checked proof can thread it directly through the same loop.
pub(in crate::surface::proof) fn interpret_sequence<S, T, E>(
    state: S,
    steps: impl IntoIterator<Item = T>,
    mut advance: impl FnMut(S, T) -> Result<ArmResult<S, E>, ClickError>,
) -> Result<ArmResult<S, Vec<E>>, ClickError> {
    interpret_sequence_with_evidence(state, Vec::new(), steps, |state, mut evidence, step| {
        Ok(advance(state, step)?.map(|item| {
            evidence.push(item);
            evidence
        }))
    })
}

/// A linear prefix or restoration scope supplies only continuing operations.
pub(in crate::surface::proof) fn interpret_linear_sequence<S, T, E>(
    state: S,
    steps: impl IntoIterator<Item = T>,
    mut advance: impl FnMut(S, T) -> Result<(S, E), ClickError>,
) -> Result<(S, Vec<E>), ClickError> {
    let result = interpret_sequence(state, steps, |state, step| {
        let (next, evidence) = advance(state, step)?;
        Ok(ArmResult::continuing(next, evidence))
    })?;
    Ok((
        result
            .continuation
            .expect("linear operation always continues"),
        result.evidence,
    ))
}

/// A deferred arm can be reached from several checked outcomes. Account for
/// its continuation once across those visits, independently of its parent.
/// A split in an unselected arm has no entry and owes no continuation.
#[derive(Default)]
pub(in crate::surface::proof) struct Continuations(std::collections::BTreeMap<usize, bool>);

impl Continuations {
    pub(in crate::surface::proof) fn record(&mut self, site: usize, continues: bool) {
        *self.0.entry(site).or_default() |= continues;
    }

    pub(in crate::surface::proof) fn unreached(self) -> Option<usize> {
        self.0
            .into_iter()
            .find_map(|(site, reached)| (!reached).then_some(site))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_continuations_restore_in_order_and_only_resume_live_paths() {
        let outer = ContinuationStack::outer(&6);
        let middle = outer.push(&5, &4);
        let inner = middle.push(&3, &2);
        let record = |mut steps: Vec<i32>, step: &i32| {
            steps.push(*step);
            Ok::<_, ()>(steps)
        };
        assert_eq!(inner.depart(&1, vec![], record), Ok(vec![1, 3, 5]));
        assert_eq!(
            inner.resume(&1, vec![], &0, record, |steps, next, _| record(steps, next)),
            Ok(vec![0, 1, 2, 3, 4, 5, 6])
        );
        let mut visited = vec![];
        let stopped = inner.resume(
            &1,
            (),
            &0,
            |(), boundary| {
                if *boundary == 3 { Err(()) } else { Ok(()) }
            },
            |(), next, _| {
                visited.push(*next);
                Ok(())
            },
        );
        assert_eq!(stopped, Err(()));
        assert_eq!(visited, [0, 2]);
        let transferred = inner.resume(&1, vec![], &0, record, |steps, next, pending| {
            if *next == 2 {
                pending.take();
            }
            record(steps, next)
        });
        assert_eq!(transferred, Ok(vec![0, 1, 2]));
    }

    #[test]
    fn pair_transfers_the_suffix_only_when_a_whole_arm_leaves() {
        let route = |arms| interpret_pair(arms, |_, arm| Ok::<_, ()>(arm)).unwrap();
        let live = || Some(ArmResult::continuing((), ()));
        let finished = || Some(ArmResult::continuing((), ()).finish());
        let refuted = || Some(ArmResult::continuing((), ()).refute());
        let partial = || {
            let mut arm = ArmResult::continuing((), ());
            arm.departures.finished = true;
            Some(arm)
        };
        assert_eq!(route([live(), live()]), PairRoute::Join);
        assert_eq!(route([partial(), live()]), PairRoute::Join);
        assert_eq!(route([None, partial()]), PairRoute::Join);
        assert_eq!(route([live(), None]), PairRoute::Join);
        assert_eq!(route([finished(), live()]), PairRoute::Resume(false));
        assert_eq!(route([partial(), refuted()]), PairRoute::Resume(true));
        assert_eq!(
            route([finished(), refuted()]),
            PairRoute::Complete { all_refuted: false }
        );
        assert_eq!(
            route([None, refuted()]),
            PairRoute::Complete { all_refuted: true }
        );
    }

    #[test]
    fn wide_partition_excludes_impossible_arms_and_preserves_each_groups_order() {
        let mut visited = Vec::new();
        let result = interpret_partition(
            [5, 2, 3, 4, 1, 0],
            |arm| {
                visited.push(arm);
                Ok::<_, ()>((arm != 3).then_some(arm))
            },
            |arm| arm % 2 == 1,
        )
        .unwrap();
        assert_eq!(visited, [5, 2, 3, 4, 1, 0]);
        let Partition::Mixed { live, finished } = result else {
            panic!("expected both exits and survivors");
        };
        assert_eq!(live, [2, 4, 0]);
        assert_eq!(finished, [5, 1]);
    }

    #[test]
    fn sequence_transfer_replaces_the_old_suffix_and_preserves_declines() {
        let mut visited = Vec::new();
        let result = try_interpret_sequence(0..3, (), Iterator::next, |mut steps, (), step| {
            visited.push(step);
            match step {
                1 => steps = 3..6,
                4 => return Err("declined"),
                _ => {}
            }
            Ok(ArmResult::continuing(steps, ()))
        });
        assert!(matches!(result, Err("declined")));
        assert_eq!(visited, [0, 1, 3, 4]);
    }

    #[test]
    fn sequence_threads_one_cursor_across_private_exits() {
        struct Cursor(usize);
        let result = interpret_sequence_with_evidence(
            (),
            Cursor(0),
            0..10_000,
            |(), Cursor(position), step| {
                assert_eq!(position, step);
                let mut checked = ArmResult::continuing((), Cursor(position + 1));
                if step == 0 {
                    checked.departures.finished = true;
                }
                Ok(if step == 9_999 {
                    checked.refute()
                } else {
                    checked
                })
            },
        )
        .unwrap();
        assert!(result.continuation.is_none());
        assert!(result.departures.finished && result.departures.refuted);
        assert_eq!(result.evidence.0, 10_000);
    }

    #[test]
    fn sequence_stops_at_last_departure_and_retains_the_terminator() {
        for finish in [true, false] {
            let steps = [1, 2]
                .into_iter()
                .chain(std::iter::once_with(|| panic!("read past termination")));
            let result = interpret_sequence(0, steps, |state, step| {
                let next = ArmResult::continuing(state + step, step);
                Ok(if step == 1 {
                    next
                } else if finish {
                    next.finish()
                } else {
                    next.refute()
                })
            })
            .unwrap();
            assert_eq!(result.continuation, None);
            assert_eq!(result.departures.finished, finish);
            assert_eq!(result.departures.refuted, !finish);
            assert_eq!(result.evidence, [1, 2]);
        }
    }

    #[test]
    fn sequence_continues_after_partial_departure_then_stops_at_exhausted_fork() {
        let result = interpret_sequence(0, [1, 2, 3], |state, step| {
            assert_eq!(state, step - 1);
            assert_ne!(step, 3);
            interpret_arms(
                [true, false],
                |private| {
                    let arm = ArmResult::continuing(state + 1, private);
                    Ok(if private {
                        arm.finish()
                    } else if step == 2 {
                        arm.refute()
                    } else {
                        arm
                    })
                },
                |_, _| panic!("at most one survivor"),
            )
        })
        .unwrap();
        assert!(result.continuation.is_none());
        assert!(result.departures.finished && result.departures.refuted);
        assert_eq!(result.evidence, [vec![true, false], vec![true, false]]);
    }

    #[test]
    fn nested_departures_keep_evidence_and_only_join_live_states() {
        let nested = interpret_arms(
            [0, 1, 2],
            |n| {
                let arm = ArmResult::continuing(n, n);
                Ok(match n {
                    0 => arm.finish(),
                    1 => arm.refute(),
                    _ => arm,
                })
            },
            |_, _| panic!("only one arm continues"),
        )
        .unwrap();
        let joined = interpret_arms([nested, ArmResult::continuing(3, vec![3])], Ok, |a, b| {
            Ok(a + b)
        })
        .unwrap();
        assert_eq!(joined.continuation, Some(5));
        assert!(joined.departures.finished && joined.departures.refuted);
        assert_eq!(joined.evidence, [vec![0, 1, 2], vec![3]]);
    }

    #[test]
    fn exhausted_split_keeps_both_certificates() {
        let result = interpret_arms(
            [true, false],
            |live| {
                let arm = ArmResult::continuing((), live);
                Ok(if live { arm.finish() } else { arm.refute() })
            },
            |_, _| panic!("no states to join"),
        )
        .unwrap();
        assert!(result.continuation.is_none());
        assert_eq!(result.evidence, [true, false]);
    }
}
