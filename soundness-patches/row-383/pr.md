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

The comparison is now refused when one side is an allocation this function made or a call returned, and the other is not shown live, unless the facts show that the addresses differ, that the two are one pointer, or that one is null.

An equality of addresses alone does not allow it, since a proof may assume it for one of its cases.

## What changes for existing proofs

6 mdtests change; no example does. Two proofs that passed are refused: `a_slot_an_allocates_callee_wrote_is_compared_with_its_result.md` needs `ensures *slot == result` on `mk`, and `a_reused_blocks_contents_are_read_through_its_own_pointer.md` tests a program that has undefined behavior, so it now expects the refusal. Four that expected a failure get the new message.

Correct code that is refused, with its way round: a new node compared with a pointer the function does not own. `views` it, split on null and `unfold`, or compare before the free.

## Still open

Listed in `docs/concepts/undefined-behavior.md`: a comparison inside a callee that is given both pointers; a block inside a returned resource that the contract does not show at the call; a pointer known only to have the same address; the same comparison through `uintptr_t`; a new local against a pointer to an ended one.

## Checks

Unit, API and scaling tests: 11,238 pass. Gate tests: 365 of 366; `mdtests` fails on the 6 files above until they are edited. Clippy passes, apart from `useless_conversion` in `src/surface/proof/driver/claims.rs`, already on the base. Fact-stability audit: the same 1 difference and 242 refusals as the base. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43KQjZ8S7h38ySBg1xz
