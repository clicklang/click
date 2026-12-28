Title: Let a call view a resource beside owners at unrelated addresses

Design check
- Part: checking a call's borrow of a folded resource (fast)
- Why this part: every call that views a held resource must know the resource's memory is apart from what the caller keeps.
- Fast: one lookup of the lent resource's occurrence among the caller's held resources, instead of comparing its body with their addresses. The list of held resources is prepared once, by the first resource a call lends; with a `with` open, that costs the open scopes. Scaling test `a_held_head_is_lent_beside_symbolic_owners_without_a_boundary_check`: constant beside 4, 16, 64 and 256 unrelated owners.
- Slow: unchanged
- Fact-stable: no term is built differently, and no fact is read to lower one
- Failure: unchanged; an undecided case is still refused with the separation it needs, spelled so it can be pasted into a `have`

## Problem

A caller holding `one(p)` and `*x` could not call a function that only views `one(p)`. Click asked for a proof that the resource's body is separate from `*x`, though holding both already means they are separate.

## Change

A folded resource the caller holds is now known to be apart from the caller's other owners, with two limits:

- The definition must own every cell its size and addresses are read from. Otherwise its body may have moved onto another owner since it was folded.
- The resource must not be open in a `with`, where it is listed beside its own body. `an_open_resource_is_not_lent_apart_from_its_own_body` covers this.

All other cases are checked as before.

## Changed test

`an_ownership_boundary_refusal_spells_a_goal_that_pastes_back` checks that a refusal prints a goal you can paste back. Its program was correct and is now accepted, so it no longer showed a refusal. The resource now reads its length from a cell it doesn't own, which is still refused. The expected message is unchanged.

## Tests

Three new mdtests and one scaling test. Full gate, before the latest merge with master: 11,387 tests passed. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
