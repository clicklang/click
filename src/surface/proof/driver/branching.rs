//! A split retains evidence from every arm, including arms which left the
//! enclosing proof. Only continuing states are arguments to the join.
use crate::surface::ClickError;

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

    pub(in crate::surface::proof) fn finish(mut self) -> Self {
        self.departures.finished |= self.continuation.take().is_some();
        self
    }

    pub(in crate::surface::proof) fn refute(mut self) -> Self {
        self.departures.refuted |= self.continuation.take().is_some();
        self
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
    mut check: impl FnMut(A) -> Result<ArmResult<S, E>, ClickError>,
    mut join: impl FnMut(S, S) -> Result<S, ClickError>,
) -> Result<ArmResult<S, Vec<E>>, ClickError> {
    let mut continuation = None;
    let mut evidence = Vec::new();
    let mut departures = Departures::default();
    for arm in arms {
        let checked = check(arm)?;
        evidence.push(checked.evidence);
        departures |= checked.departures;
        if let Some(state) = checked.continuation {
            continuation = Some(match continuation {
                Some(previous) => join(previous, state)?,
                None => state,
            });
        }
    }
    Ok(ArmResult {
        continuation,
        evidence,
        departures,
    })
}

/// The state before a fork belongs to its enclosing block. Advance the
/// block once and give each successor the resulting state and evidence.
pub(in crate::surface::proof) fn interpret_sequence<S, T, E>(
    mut state: S,
    steps: impl IntoIterator<Item = T>,
    mut advance: impl FnMut(S, T) -> Result<(S, E), ClickError>,
) -> Result<(S, Vec<E>), ClickError> {
    let mut evidence = Vec::new();
    for step in steps {
        let (next, checked) = advance(state, step)?;
        state = next;
        evidence.push(checked);
    }
    Ok((state, evidence))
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
