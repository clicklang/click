# Ask which block a call gave back when it took a list

```text
Design check
- Part: symbolic execution of a call, where it decides which allocations it freed (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: the returned and consumed allocations are filed by the equality class of their address, so each is one lookup.
  Whether two are stated apart is two exact lookups. Scaling test:
  `a_call_that_returns_nodes_beside_a_list_reads_only_what_it_is_given` (4 and 16 returned nodes, 2 and 16 kept ones)
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`
```

## Problem

1. A call that takes a list may free its first node. Any block the call gave back made Click assume that the node might have come back, even when the contract says `ensures result != p`. A pointer to the node stayed usable.
2. A push that says `ensures result == n` and gives back `list_at(result)` counted `n` as freed, although the list owns it. Correct callers were refused.

## Change

1. A returned block is ruled out if the contract says that it is another one, or if it is another block the call took. A returned resource with one case that holds no other resource is read as the allocations it names.
2. A consumed block that a returned list, or another resource with several cases, could own at its own parameter isn't counted as freed. If the resource says that it owns no allocation, the block still counts.

184 net source lines, most of them in `src/kernel/functions/given_up_folds.rs`.

## Still accepted

If the contract doesn't say whether the returned node was the list's first, a pointer to that node stays usable (`mdtests/a_pointer_to_a_list_stays_usable_while_a_returned_node_may_be_its_first.md`).

## Checked

On 53e7d4c546, over master f77ae569a6:

- `scripts/check.sh`: 11,479 tests passed, then the 5 that run apart. Clippy is clean.
- Fact-stability audit, on the mdtests that mention `free`, `realloc` or `allocation(`: 0 of 74,171 fail.
- Raise-lower audit on the same files: 10 of 16,147 facts fail. Six are in this change's new tests and have no source form: the case of a returned list, its containment, and `viewable` of a returned node. Master has the same gaps: it leaves five of the six in these tests, and the sixth in a similar program it accepts.

Not run: the nightly suite, the red-black tree and the Bitcoin proofs. The nightly raise-lower count will rise by these six.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
