# Record the block a call frees through a resource with a field

Design check
- Part: the state update after a verified call (fast)
- Why this part: whether a call freed a block decides which later pointer uses are defined, on every path
- Fast: a kept view reads its one owner's body, once per freed block, and looks up one allocation in it. The freed block's coverage is decided at most twice for the kept resources and twice for a held mutex: once as it stands and, only if that would refuse, once under what the consumed resources state; adjacent pieces are joined from the block's start, one lookup each, up to the first gap. The memory given is indexed once per call, and once more in that second case. The facts are the plain bodies' own facts and the order of the given ranges' ends; they are read once per call and used for this check only. Scaling tests `a_call_freeing_a_variable_size_array_in_pieces_is_linear_in_them` (4, 8, 16 pieces) and `a_call_freeing_an_array_is_linear_in_the_facts_of_its_resource` (8, 16, 32 facts). A stated separation from a held mutex is found through the existing index by the block and the mutex. Scaling test `a_call_freeing_a_struct_given_by_field_is_linear_in_its_fields` (4, 8, 16 fields). Scaling tests `a_call_freeing_beside_a_struct_owned_by_field_is_linear_in_its_blocks` (4, 8, 16 blocks) and `a_free_beside_folded_lists_is_linear_in_their_published_cells` (2, 4, 8 lists and fields). It also opens the instances the call was given or returned, found by family in the resource context, and each definition by name; for a kept view, only the one owner that supplies it, once per freed block. The walk over kept resources that may name the block is the existing one. A body that does not evaluate is read once more, visiting each clause once, and each clause of the field-free resources nested in it: scaling test `a_call_given_a_resource_with_an_unbounded_size_is_linear_in_its_clauses` (4, 8, 16 clauses, and 4, 8, 16 nested resources). Scaling test `retiring_blocks_through_instances_costs_a_fixed_amount_more_than_without_a_field`: 2 and 6 blocks given, 6 kept, each at most 150 work units per given block above the same call without a field. That existing cost already grows faster than linearly: 379, 2,424 and 7,330 work units for 2, 8 and 16 blocks without a field, and 552, 2,673 and 6,717 with one. This change does not fix that growth.
- Slow: no change
- Fact-stable: no change to lowering of program terms. A condition in a resource body is read only to decide whether the body can be opened; undecided leaves it folded
- Failure: the existing "use of a pointer into a freed allocation"

## The hole

A call that takes a block through a resource with a `field` was treated as freeing nothing, so the caller could go on using the old pointer. The same call through a resource without a field was handled correctly.

Two refusals of correct programs are fixed with it: freeing a node beside a list whose first node a loop published as readable (row 433), and a call that frees a node beside a list that may be empty (row 434).

## The change

- A call now opens the instances it takes and returns to see which blocks they own, including blocks owned through named children and through field-free resources inside them.
- A size such as `n * 8` may be in range only by a fact the body states, or that only the code folding the resource knew. A held resource whose body doesn't evaluate is read once more under both, counting what the field-free resources nested in it state and need. A consumed resource that may own an allocation and still can't be read refuses the call; before, the call counted as freeing nothing.
- When a call would otherwise be refused, the memory it was given is read from every resource it takes, so an array may be split over several.
- The block's creation record moves with the instance. Without it a correct program that allocates, folds and hands over a block would be refused.
- A block inside a returned instance is not recorded as newly live, so a loop may still replace its block on each pass.
- A view the caller keeps is accepted beside the freed block when the folded owner that supplies it owns those bytes, and either also holds the allocation they are in or the freed block was owned whole, in one piece or field by field. The body is read in its chosen `match` arm too, for a call and for a plain `free`.
- A kept resource that owns everything it names and views nothing, such as a list that may be empty, is accepted.
- A call beside a held mutex no longer owes a separation from the mutex's storage when the freed block was owned whole: initializing a mutex gives up its storage. For a block of variable size, a separation stated in elements (`memory(d[0..cap])` for `cap * 4` bytes) now counts too.
- A block of variable size may be given in elements, and in parts that meet at a symbolic place, such as `d[0..len]` and `d[len..cap]`, or around a spare slot `d[len]`. The bounds on `len` and `cap` may be stated inside the resource.

## What still isn't covered

- Loops that replace a block (row 430), and loops that forget a memory cell holds a freed pointer.
- Definitions with witnesses, or with a condition the facts don't decide, stay folded.
- A cell whose link to the freed block is stated only by a `fact` inside a folded resource: `fact q->next == t`, with `t` freed. Master has this gap when the resource is given away before the free, or when the call takes the block through a resource with a field. This change refuses the second kind once the kept resource is unfolded or the contract states `q->next`. It also accepts one kind master refuses: a plain `free`, or a call taking the block through a resource without a field, beside the folded resource. Master refused the correct twins of those as well. I found only undefined behavior this way, no wrong value.
- A contract that doesn't say whether the block came back, or that may replace a block inside a resource the caller keeps.
- A block held in a resource whose body is a `match`, when the call gives back a different one.
- A cell the caller keeps inside a named child of a resource, when a call that frees its block is given only the rest of it. A verified body can't free a block it doesn't own whole, so this needs an `extern` contract that understates what it takes.

## Correct programs this refuses

These use a resource with a field. A call that both views a cell and consumes a block (`views o[0..1]; consumes h: blk(x);`) now owes a separation it can't find while the block is folded. Unfolding the resource and folding it again just before the call (`let { m: m } = unfold(h); let h = fold(blk(q), { m: m });`) often helps, and so does stating the separation in the contract for a block of fixed size. Of the random correct programs master `6534df660e` accepts, this refuses 66 of 803 with fixed-size blocks and 21 of 144 with variable-size ones; unfolding and folding, before the right calls, recovers 50 and 12 of them. The other 25 are refused on master too when the resource has no field: most use a cell whose block was replaced, after a call that frees one block and gives another back. A call's cost grows linearly with the kept resources that have a field, at about twice the rate before (about 457 work units each instead of 221). A caller that keeps a second resource with a field whose body only `views` memory is refused too. So is a block given partly under an equal pointer's name beside kept memory. Bounds count only when the freed resource's own body or the path states them, not another resource's body. An array whose spare slot is its last, with only `cap == len + 1` stated, also needs `len < cap`. An array given in two pieces that meet at `n` and end at `n * 2` is refused; write it as one piece, `q[0..n * 2]`. A 64-bit count times a plain 4, such as `cap * 4` or `cap * sizeof(int32)`, can't be read in any resource, and `fold` can't make one; write `cap * 4u64`. A block given in two or more pieces needs an upper bound on its size, such as `fact n < 1000`. A caller that keeps `blk(r, n)` while giving away `blk(p, n)`, where the body owns `q[0..1]` and `allocation(q, n)`, needs `fact 4 <= n`. A call given `allocation(x, sizeof(struct s))` and only some fields, beside another kept resource, needs `owns *x`. A caller that only has `views *q`, or a C++ reference, and reads it after a call frees `p` needs `requires separate(memory(*p), memory(*q))`; without a field master already asks for this. A kept resource with a view inside `if o != 0 { ... }` needs that condition stated.

## Tested

On `cb9f3ec0e8`, which contains master `5976a08b98`:

- `scripts/check.sh` passed: 11,490 tests, then the 5 in its second part, which cover the mdtests and examples. It went over its ten-minute budget on a machine with four cores and one build job.
- `cargo clippy --all-targets -- -D warnings` is clean.
- `click audit fact-stability` over `mdtests` and `examples`: 0 failing of 1,024,890 lowerings and reads.
- All 251 scaling tests pass, and `design/` gives the same verdicts as master `6534df660e`.
- Arena example: 8.28 million work units in all, up from 7.97 million (+3.9%); its 21 calls +42%.
- The nightly suite was not run, except by name: `frozen_mutex_composition_verifies` and the new scaling tests pass.

No existing proof was edited.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
