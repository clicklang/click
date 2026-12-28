# Notice when a call frees a block through a resource with a field

```text
Design check
- Part: the state update after a verified call (fast)
- Why this part: whether a call freed a block decides which later pointer uses are defined, on every path
- Fast: a kept view reads its one owner's body, once per freed block, and looks up one allocation in it. The freed block's coverage is decided at most once for the kept resources and once for a held mutex; adjacent pieces are joined from the block's start, one lookup each, up to the first gap. Scaling test `a_call_freeing_a_struct_given_by_field_is_linear_in_its_fields` (4, 8, 16 fields). Scaling tests `a_call_freeing_beside_a_struct_owned_by_field_is_linear_in_its_blocks` (4, 8, 16 blocks) and `a_free_beside_folded_lists_is_linear_in_their_published_cells` (2, 4, 8 lists and fields). It also opens the instances the call was given or returned, found by family in the resource context, and each definition by name. The walk over kept resources that may name the block is the existing one. Scaling test `retiring_blocks_through_instances_costs_no_more_than_without_a_field`: 2 and 6 blocks given, 6 kept, each no dearer than the same call without a field. That existing cost already grows faster than linearly: 629, 3,283 and 25,179 work units for 2, 8 and 32 blocks without a field. An earlier build of this change measured 454, 2,284 and 16,654 with one. This change does not fix that growth.
- Slow: no change
- Fact-stable: no change to lowering of program terms. A condition in a resource body is read only to decide whether the body can be opened; undecided leaves it folded
- Failure: the existing "use of a pointer into a freed allocation"
```

## The hole

A call that takes a block through a resource with a `field` was treated as freeing nothing, so the caller could go on using the old pointer. The same call through a resource without a field was handled correctly.

Two refusals of correct programs are fixed with it: freeing a node beside a list whose first node a loop published as readable (row 433), and a call that frees a node beside a list that may be empty (row 434).

## The change

- A call now opens the instances it takes and returns to see which blocks they own, including blocks owned through named children and through field-free resources inside them.
- The block's creation record moves with the instance. Without it a correct program that allocates, folds and hands over a block would be refused.
- A block inside a returned instance is not recorded as newly live, so a loop may still replace its block on each pass.
- A view the caller keeps is accepted beside the freed block when the folded owner that supplies it owns those bytes, and either also holds the allocation they are in or the freed block was owned whole, in one piece or field by field. The body is read in its chosen `match` arm too, for a call and for a plain `free`.
- A kept resource that owns everything it names and views nothing, such as a list that may be empty, is accepted.
- A call beside a held mutex no longer owes a separation from the mutex's storage when the freed block was owned whole: initializing a mutex gives up its storage.

## What still isn't covered

- Loops that replace a block (row 430), and loops that forget a memory cell holds a freed pointer.
- Definitions with witnesses, or with a condition the facts don't decide, stay folded.
- A contract that doesn't say whether the block came back, or that may replace a block inside a resource the caller keeps.
- A cell whose link to the freed block is stated only by a `fact` inside a folded resource: `fact q->next == t`, with `t` freed. Master has this gap when the resource is given away before the free, or when the call takes the block through a resource with a field. This change refuses the second kind once the kept resource is unfolded or the contract states `q->next`. It also accepts one kind master refuses: a plain `free`, or a call taking the block through a resource without a field, beside the folded resource. Master refused the correct twins of those as well. Attempts to get a wrong value this way found only undefined behavior.

## Correct programs this refuses

These use a resource with a field. A call that both views a cell and consumes a block (`views o[0..1]; consumes h: blk(x);`) now owes a separation it can't find while the block is folded. Before the call, write `unfold(h); have separate(memory(q[0..4]), memory(a[0])) by close(); let h2 = fold(blk(q), { m: old(h.m) });`, or state the separation in the contract. A caller that keeps a second resource with a field whose body only `views` memory is refused too. So are a few unusual shapes, such as a block split at a symbolic `k` inside a resource with a field.

## Tested

On master `11bbb1953e` with the changes for rows 380 and 381: `scripts/check.sh` passed (11,437 tests, and the mdtests and examples), and `cargo clippy --all-targets -- -D warnings` is clean. The gate went over its ten-minute budget on a machine with four cores and one build job. The nightly suite was not run, except by name: `frozen_mutex_composition_verifies` and the new scaling tests pass. No existing proof was edited.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
