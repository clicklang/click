# Count a block that a call or loop may have replaced as freed

A call or a loop may free the block that a resource holds and put another one in its place. The resource looks the same afterwards, so a pointer saved from it before was still usable, although it pointed to a freed block. Wrong programs were accepted:

- after a call that borrows the resource, or that takes it and gives it back;
- after a loop whose pass frees a block and makes another, and in its later passes;
- after a call or loop that empties a list held in a box;
- after `pthread_join`, when the worker's contract borrows the resource.

Such a pointer is now refused unless the contract or invariant shows that the resource still owns the block. If the block is owned only in some cases of a `match`, or under an `if`, the case must be shown too: the callee may free the block and return the empty case. This closes gaps that `docs/concepts/undefined-behavior.md` described.

When a loop has several ways out, a block that one of them may have freed now counts as possibly freed after the loop. A block that one way out certainly frees and another keeps is still refused where they meet, as before.

The cost: a pointer saved from a resource needs one more line of contract to stay usable.

- After a call, the callee says that the cell is unchanged: `ensures h.c == old(h.c)`. If it consumes `h` and produces `g`: `ensures g.c == old(h.c)`.
- If only some cases own the block, the case as well: `ensures h.mode == old(h.mode)`. A list whose empty case says `p == 0` needs no such line.
- After a loop that may free a block it did not make, an invariant says it: `c == p`, or `h.c == old(h.c)` for a pointer kept in a field. A cell the loop only views needs none. For the old head of a list that grows at the front, if the loop also frees a block it was given, the loop must own only the new nodes, as a segment that ends at the old head.

If the loop also works on a second box, or has two ways out, it may need `h.q == at(loop(0).entry, h.q)` too.

Not possible yet: a loop with one way out that replaces the block and reads the pointer again, and another that calls a function which keeps the block, when the pointer is used after the loop.

A block also counts when only the code that made the resource knew that its size is in range, such as `allocation(q, n * 8)` with an `int` `n`.

Still not covered, and documented:
- a pointer to a later node of a list, `x = v->next`, after a call that borrows the list;
- a use of `p` after `r = keep(p)`, where `keep` gives back another list;
- a pointer known only as a resource's field, `s = get(h)` with `ensures result == h.q`, if the caller does not know the resource's case or condition, or the resource owns memory through a witness;
- a pointer saved from a resource that names its block through a witness, `let q: int32* where b->p == q`;
- a pointer that one pass of a loop copies from a cell for the next pass to use, when a call there frees the block;
- a pointer that a loop assigns in one arm while another arm frees its block;
- a pointer used in the pass that frees its block through a local the loop assigns, when that pass then returns.

Design check
- Part: the function call rule and the loop exit and next-pass rules (fast)
- Why this part: every call or loop that holds a resource owning an allocation needs it before the next use of a pointer; no search is added.
- Fast: each resource lent, or given up by the loop, is looked up once in its definition, and each block it could own once in the equality graph by its address class. What the caller keeps is not read. Bodies are read down to the resources inside them, each family once on a path; a family met again inside itself reads no further cells. A loop looks up only the resources that changed since it was entered and those a freeing pass changed, and only when a pass frees a block it did not make. To see that a cell was only viewed, it reads the steps from its entry to its head once and looks the cell up in the recorded kept ranges. Where a loop's ways out meet, each block that any of them freed is marked once on each way out. Facts about what a returned resource holds are restated for the marked memory; the work is the facts the call added.
- Scaling tests: `a_call_that_borrows_holders_costs_what_it_borrows` (2, 4, 8, 16 lent, then 2 to 16 kept beside one), `a_loop_that_replaces_a_block_costs_what_it_carries_and_reads` (4, 8, 16, then 4, 8, 16 unrelated), `a_call_that_borrows_resources_with_cases_costs_what_it_borrows` (4, 8, 16 lent, nested, and cases), `a_loop_that_replaces_a_block_on_its_way_out_costs_its_ways_out` (2, 4, 8 ways out; 4, 8, 16 blocks freed before).
- Slow: unchanged; no tactic or expansion output changes.
- Fact-stable: lowering is not touched. 0 failing of 1,060,275 lowerings and reads; 242 refused without facts, the same number as before the change.
- Raise-lower: 29 of 202,988 facts fail, the same ones as on master.
- Failure: `use of a pointer into a freed allocation`, as for a definite free; or `the next pass of the loop may read the local ..., which this pass leaves pointing into a freed allocation`.

Tests
- 41 new mdtests. Three existing mdtests are still refused, with an earlier message: the saved pointer is refused before the comparison is looked at.
- 10,813 files that include all mdtests and examples, against master: 18 newly refused, all new tests of this change; none newly accepted. `design/`: 194 files, no regression.
- Generated programs, against master (wrong ones accepted before / after / correct ones lost): calls that replace a block (360 wrong, 360 correct) 240 / 0 / 0; loops that replace a block (36 wrong, 36 correct) 36 / 0 / 0; one block under two equal names (536 wrong, 536 correct) 360 / 144 / 0. Of the 144, 32 are a `match` resource given back beside `ensures result != x`, to be fixed separately. The other 112 are a documented gap: the contract does not say whether the returned block is the old one.
- Of 15,224 generated programs that master verifies, 6 correct ones are lost, all loops that also free another block. 177 correct control-flow programs that use no old pointer: none lost. In a second set of 2,168 correct programs, 22 are lost: 20 verify again with one more line of contract, 2 have no way round yet.

json-c, cJSON and linux-rbtree: nothing newly refused; `cjson-parse-string-tokens.click` fails on master too.

Not run: the rest of the nightly suite, including Bitcoin Core.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
