# Refuse a list's first node after a call takes the list

```text
Design check
- Part: symbolic execution of a call to a function with a contract, and the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: reads the resources the contract takes and gives back, and the clauses of their definitions,
  found by name. Scaling test `a_call_that_gives_up_lists_costs_what_it_is_given`: work follows the
  lists given to the call, at 2, 8 and 32, and doesn't change with 2, 8 and 32 others held beside it
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`
```

## Problem

With `void drop(struct node *p)` declared as `consumes x: list_at(p)`, `p` stayed usable after
`drop(p)`. A list may be empty, so it has no definite allocation, and the call recorded no freed
block. The same contract written with `consumes allocation(p, ...)` was already handled.

## Change

When a call takes a resource defined by a `match`, the blocks its cases own at the resource's own
parameters are recorded as possibly freed, unless something the call gives back could own them. A
block at a pointer known to be null isn't recorded. This is decided once the call's `ensures` are
known, so a returned list that they show to be empty doesn't count.

The first commit repairs a loss that is on master already. After a call with `ensures result == p` and a
call that frees the result, using an unrelated argument `r` was refused, because all the caller's
pointers share one block in the graph. The freed block is now filed at `p`'s place among them.

A checked function can't lose a list: Click refuses one that takes a list and neither frees it nor
gives it back. So a block that's given up is a block that was freed.

It is 229 source lines, and the first commit adds 54 more. The work grows by about 50 to 80 units for
each list given to a call, and by nothing for lists the caller keeps. Many frees in a row cost the same
as before, at 16 and 64.

## What is lost

- One of 28 correct list programs written for this: the call takes the list and gives back an
  abstract resource, `produces reg(p)`, whose definition says nothing about the block. The caller
  can't use `p` after that. Master already refuses the same program when the call takes
  `allocation(p, ...)` instead of a list. `ensures result == p`, or giving the list or its block back
  under any name, keeps `p` usable.

The other 27 include reversing, appending, inserting and filtering a list, splitting it in two,
queues and slots that take it, a second list used after the first is freed, and giving it back as
another resource or inside a larger one.

In this repository, only `examples/cpp-stack` and 9 older mdtests have a contract that consumes such
a resource, and they all still verify or are refused as they state. No sidecar in `integrations/`
defines one, and neither does any Rust example.

## Still accepted, and a compiler can give a wrong result

- The same after a loop that frees the list, instead of a call.
- A pointer to the second or a later node.
- A pointer to the first node when the call gives back something else that could own the block, even
  if it doesn't.

## Checked

On master 7d4cbb6d1c:

- `scripts/check.sh` passes: 11,312 tests, then 5 more, including all mdtests. Clippy is clean.
- Audits on the mdtests that use `free` or `realloc`: fact-stability finds nothing in 52,145 checks.
  Raise-lower lists 8 facts that come back in another form, as before, and 1 that doesn't come back,
  which is on master too.
- Not run: the nightly suite, cJSON, json-c, rbtree and Bitcoin.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
