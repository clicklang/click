# Refuse comparing a new allocation with a pointer that may be stale

```text
Design check
- Part: evaluation of `==` and `!=` (fast)
- Why this part: the program has undefined behavior there, so no proof step can supply it
- Fast: per comparison, a fixed number of keyed reads per operand: its block in the pending, live and returned allocations; the owner its equality class selects; two decided conditions. Test `possibly_stale_comparisons_ignore_unrelated_blocks_and_resources`, sizes 8, 32, 128, growing freed, live and returned blocks, held resources and equal pointers
- Fact-stable: facts only allow the comparison or refuse it; the compared term is unchanged. One side fact is added: a pointer known null differs from a live object's
- Failure: "comparison of a new allocation with a pointer that is not shown to point to a live object ...; own or view its object, show it null, or compare before the `free`"
```

After `free(p)`, a pointer `q` kept from that block is indeterminate, and `malloc` may return the same address. Click left `q == n` undecided and verified both cases. GCC at `-O2` takes the two to differ, so Click proved `f(p, p) == 7` for a program that returns 1.

The comparison is now refused when one side is an allocation this function made or a call returned, and the other is not shown live (a new block given to a call that may free it no longer counts), unless the facts show that the addresses differ as integers, that the two are one pointer, that both are in the same live block (such as an end returned under `ensures result == a + n`), or that one is null.

An equality of addresses alone does not allow it, since a proof may assume it for one of its cases.

## What changes for existing proofs

6 existing mdtests change, in commit b84f5668a4; no example does. Two proofs that passed are refused: `a_slot_an_allocates_callee_wrote_is_compared_with_its_result.md` now states `ensures *slot == result` on `mk`, and `a_reused_blocks_contents_are_read_through_its_own_pointer.md` tests a program with undefined behavior, so it expects the refusal; `a_new_block_at_an_equal_integer_address_is_read_through_its_own_pointer.md` is a defined version of it that verifies. Four that expected a failure get the new message.

Correct code that is refused, with its way round:

- a new node compared with a pointer the function does not own: `views` it, split on null and `unfold`, or compare before the free;
- a new block compared with a pointer that a contract places in it at an unnamed offset (`result == 0 or exists(k: int32) { ... result == a + k }`): name the offset first with `let k = obtain(...)`, or split on null;
- a block a pool hands out, compared with one given to it before: contracts that say what `give` keeps and `take` returns (`a_pool_may_return_the_block_it_was_given.md`).

## Still open

Listed in `docs/concepts/undefined-behavior.md`: a comparison inside a callee that is given both pointers; a block inside a returned resource that the contract does not show at the call; a pointer known only to have the same address; the same comparison through `uintptr_t`; a new local against a pointer to an ended one. Two of these can still prove a wrong result: with the comparison moved into a function given both pointers, or written through `uintptr_t` casts, Click proves 7 and GCC at `-O2` returns 1.

## Checks

On 12e232f07b, which includes master 9dd102bbc4: `scripts/check.sh` passes (11,280 tests and the 5 gate tests). Clippy passes with `collapsible_if` and `dead_code` allowed; both fire on master's own code. Fact-stability audit: 1 difference and 242 refusals, as before the change.

Of 9,403 proof files run separately, two more fail than before: `examples/rbtree/rbtree-erase/rbtree_erase_color_flips_red_all.click` and `design/concurrency-composition/shared_log.click`. Both fail the same way on master 9dd102bbc4 without this change. cJSON: 33 of 33 proofs, 0.02% more work. On the example and integration projects nothing is newly refused and none of 290 items costs over 2% more. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
