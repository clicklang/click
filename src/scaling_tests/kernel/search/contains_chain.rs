// Scaling tests of `resource_contains_chain` in `src/kernel/search.rs`: deterministic work measured at
// several input sizes. Included into its `contains_chain_scaling_tests` module; see "Scaling tests" in
// `docs/internals/testing.md`.

use super::*;
use crate::kernel::{Proposition, PureFactContext, Resource};

fn named(family: &str, index: usize) -> Resource {
    Resource::Composite {
        name: format!("{family}_{index:05}"),
        arguments: Vec::<crate::kernel::AlgebraicValue>::new().into(),
    }
}

fn contains(parent: Resource, child: Resource) -> Proposition {
    Proposition::ResourceContains {
        parent: Box::new(parent),
        child: Box::new(child),
    }
}

/// The links found over a chain of `links`, beside `unrelated` other facts and
/// `siblings` more children of its first resource, and the work to find them.
fn follow(links: usize, unrelated: usize, siblings: usize) -> (Option<usize>, usize) {
    let mut context = PureFactContext::new();
    let chain = (0..links).map(|i| contains(named("chain", i), named("chain", i + 1)));
    let other = (0..unrelated).map(|i| contains(named("other", i), named("other", i + 1)));
    let more = (0..siblings).map(|i| contains(named("chain", 0), named("sibling", i)));
    for fact in chain.chain(other).chain(more) {
        context = context.assume_proposition(fact);
    }
    let (from, to) = (named("chain", 0), named("chain", links));
    let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
        resource_contains_chain(&context, &from, &to)
    });
    (found.map(|chain| chain.len()), work)
}

#[test]
fn following_containments_reads_the_chain_alone() {
    let _session = crate::kernel::VerificationSession::enter();
    let by_unrelated = [16, 64, 256].map(|unrelated| follow(4, unrelated, 0));
    assert_eq!(by_unrelated[0], by_unrelated[1]);
    assert_eq!(by_unrelated[0], by_unrelated[2]);
    let by_length = [4, 8, 16].map(|links| {
        let (found, work) = follow(links, 16, 0);
        assert_eq!(found, Some(links));
        work
    });
    assert!(by_length[2] <= 4 * by_length[0], "{by_length:?}");
}

#[test]
fn following_containments_gives_up_at_its_bound() {
    let _session = crate::kernel::VerificationSession::enter();
    let (found, near) = follow(100, 0, 0);
    assert_eq!(found, None);
    for siblings in [100, 400] {
        let (found, work) = follow(2, 0, siblings);
        assert_eq!(found, None);
        assert!(work <= near + 8, "{work} against {near}");
    }
}
