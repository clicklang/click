# Narrow the use of a list's first node after a call or loop frees the list

```text
Design check
- Part: symbolic execution of a call and of a loop's exits, and the freed-pointer check (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: reads the resources the call takes and gives back, or those the loop declares and the entries
  its exit gained, and the clauses of their definitions, found by name; a definition is
  read once for each set of arguments. Scaling tests
  `a_call_that_gives_up_lists_costs_what_it_is_given` (2, 8, 32) and
  `a_freeing_loop_records_lists_for_what_it_carries` (2, 8, 16): work follows those lists and doesn't
  change with others held beside them
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`
```

This narrows the gap and doesn't close it: see "Still accepted".

## Problem

With `void drop(struct node *p)` declared as `consumes x: list_at(p)`, `p` stayed usable after
`drop(p)`. A list may be empty, so it has no definite allocation, and the call recorded no freed
block. The same contract written with `consumes allocation(p, ...)` was already handled. A loop that
frees a list node by node had the same gap: at its exit nothing said what became of the first node.

## Change

1. **Place a block freed under a returned argument among the caller's pointers.** This repairs a loss
   that is on master already. After a call with `ensures result == p` and a call that frees the result,
   using an unrelated argument `r` was refused, because all the caller's pointers share one block in the
   graph. The freed block is now filed at `p`'s place among them.
2. **After a call.** When a call takes a resource defined by a `match` or an `if`, the blocks it could
   own at its own parameters are recorded as possibly freed, unless something the call gives back could
   own them. This is decided once the call's `ensures` are known, so a returned list that they show to be
   empty doesn't count, and neither does an allocation the caller already held beside the list, such as its
   header. A resource handed over with `moves_in` isn't freed. A checked function can't lose a list: Click refuses one that takes a list and
   neither frees it nor gives it back.
3. **After a loop.** If a pass, or the way out, frees anything, the same is recorded for each resource
   the loop declares, unless something the loop leaves could own the block.

It is 420 net source lines on top of row 377. At a loop's exit both this rule and row 377's
apply: `mdtests/pointers_to_the_first_and_last_nodes_are_not_usable_after_a_loop_frees_a_list.md`.

## What is lost

One of the 46 correct programs written for this, 28 with calls and 18 with loops. A call takes the list
and gives back an abstract resource, `produces reg(p)`, whose definition says nothing about the block.
Master already refuses the same program when the call takes `allocation(p, ...)` instead of a list.

In a second worker's set, 4 correct programs are lost, all for that reason: a call keeps the list in an
abstract resource, and the old pointer is then used or compared (`abs_inside_box`, `abs_not_mentioned`,
`abs_put_get`, `store_abstract`). In a third's, mostly random
programs, none of 5,139 is lost and 558 more false ones are refused. That set also has 71 programs that nobody
could label, and 36 of them are newly refused: in those read, the call takes the list and gives back only an
abstract token, `produces tok(k)`. If the callee keeps the list behind the token, they are correct.

The others include reversing, appending, inserting and filtering a list, splitting it in two, queues and
slots that take it, a second list used after the first is freed, giving it back as another resource or
inside a larger one, a list held beside a loop or carried by it, and a loop that frees only blocks it
made itself.

In this repository, only `examples/cpp-stack` and 9 older mdtests have a contract that consumes such a
resource, and they all still verify or are refused as they state. No sidecar in `integrations/` defines
one, and neither does any Rust example.

## Still accepted, and a compiler can give a wrong result

Of 69 false programs in another worker's set, master accepts 63. With this change and the two that follow it,
20 are still accepted. They are tracked as row 406:

- Something given back could own the node but doesn't: a second list handed along, or a list that comes
  back and is freed later (`r = reverse(p); drop(r);`). The block isn't looked at again when that list goes
  away. Refusing unless a returned resource names the node would close many of these, but it loses 23 more
  correct programs, with push, append, insert, reverse and filter among them.
- A list inside another object: a call takes `box(h)`, which owns the list at `h->first`, and the old
  `h->first` is used.
- The call gives back the list's header as a named resource, `owns hbox(h)`. The same contract with
  `owns *h` and `allocation(h, ...)` written out is refused. Skipping any resource the caller already held
  would be wrong: a header that owns a list may have had the node pushed onto it.
- An allocation written at an offset, `owns allocation(p + 0, ...)`. Only a plain parameter is recognised.
- A pointer to the second or a later node.
- A use inside the loop, in a pass after the one that freed the node. The list held there could still
  own it.

## Cost

About 50 to 80 units for each list given to a call, and nothing for lists the caller keeps. Many frees
in a row cost the same as before, at 16 and 64.

| Loop that frees a list | Work before | With the change |
|---|---|---|
| 2, 8, 32 other lists held beside it | 3,734, 9,398, 32,054 | 3,739, 9,403, 32,059 |
| 2, 8, 32 other lists the loop declares | 4,987, 14,425, 52,177 | 5,161, 14,599, 52,351 |

## Checked

On d49a5a1e13, over row 377 (ce14c2b812) and master d072f3b1b0:

- `scripts/check.sh`: 11,361 tests passed, then the 5 that run apart.

On 14454422fe, which adds the stored-block fix and row 381 on top:

- `scripts/check.sh`: 11,362 tests passed, then the 5 that run apart.
- Clippy, all targets, warnings refused: one error, `let_and_return` at `kernel/tests/resource_tests.rs:740`. It is on
  master already (#8107) and has its own one-line fix. Nothing else.
- `fact-stability` audit over the proofs whose tests mention `free` or `realloc`: 0 of 56,324 differ.
- `raise-lower` audit over the same proofs: 11 of 11,772 facts fail, the same 11 as without the change.

On earlier versions of this change, and not repeated since:

- cJSON (33 of 33) and json-c (16 of 16) verify on 8c343582f3. Neither frees a list, so this shows no harm, not that
  the new cases work.
- No proof step costs more than on master beside 2 to 128 unrelated lists or integers.

Not run: the nightly suite, the red-black tree and the Bitcoin proofs.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
