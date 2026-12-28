# Record the blocks a call takes through a resource with a field

```text
Design check
- Part: the state update after a verified call (fast)
- Why this part: whether a call freed a block decides which later pointer uses are defined, on every path
- Fast: opens the instances the call was given or returned, found by family in the resource context, and each
  definition by name; for a kept view, only the one owner that supplies it, once per freed block. The walk over
  kept resources that may name the block is the existing one. Scaling test
  `retiring_blocks_through_instances_costs_no_more_than_without_a_field`: 2 and 6 blocks given, 6 kept, each no
  dearer than the same call without a field. That existing cost already grows faster than linearly: 629, 3,283
  and 25,179 work units for 2, 8 and 32 blocks without a field. This change does not fix that growth
- Slow: no change
- Fact-stable: no change to lowering of program terms. A condition in a resource body is read only to decide
  whether the body can be opened; undecided leaves it folded
- Failure: the existing "use of a pointer into a freed allocation"
```

## The hole

A call that takes a block through a resource with a `field` was treated as freeing nothing, so the caller could go on using the old pointer. The same call through a resource without a field was handled correctly.

## The change

- A call now opens the instances it takes and returns to see which blocks they own, including blocks owned through named children and through field-free resources inside them.
- The block's creation record moves with the instance. Without it a correct program that allocates, folds and hands over a block would be refused.
- A block inside a returned instance is not recorded as newly live, so a loop may still replace its block on each pass.
- A view the caller keeps is accepted beside the freed block when the folded owner that supplies it owns exactly those bytes.

## What still isn't covered

- Resources with `match` stay folded until the change for conditional owners lands.
- Definitions with witnesses, or with a condition the facts don't decide, stay folded.
- A call that returns a different block (`result != x`) is not marked as freeing `x`, with or without a field. That is a separate change.
- A contract that doesn't say whether the block came back.

## Correct programs this refuses

These use a resource with a field. A call that both views a cell and consumes a block (`views o[0..1]; consumes h: blk(x);`) now owes a separation it can't find while the block is folded. Before the call, write `unfold(h); have separate(memory(q[0..4]), memory(a[0])) by close(); let h2 = fold(blk(q), { m: old(h.m) });`, or state the separation in the contract. A caller that keeps a second resource with a field whose body only `views` memory is refused too.

## Tested

`scripts/check.sh` passed on this tree (11,426 tests, and the mdtests and examples). Nightly was not run. No existing proof or mdtest was edited.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
