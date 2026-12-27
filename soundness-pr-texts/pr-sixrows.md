Title: Stop trusting what a resource said before it was opened, changed or taken

`click verify` could accept a false claim about a resource that is, or has been, open in a `with` block. It counted the open resource as separate from its own body, kept an old `separate(...)` after the resource had come to cover other memory, and let a caller read, observe or compare cells of an open resource after a call had taken or freed them. This closes all three.

Design check
- Part: resource facts and checked execution (fast); the search behind `close()` (slow, one new strategy).
- Why this part: every write must decide whether a held resource's facts still apply, and every separation must know who owns the cells.
- Fast: lookups by resource occurrence, program point, definition name, open scope, and family name with arguments. Opening a scope withdraws its own head's published views, and each step does one indexed removal per open enclosing scope. A fold or closing scope reads only its own resource's body, with one lookup per clause. No fact or resource collection is scanned. Scaling tests, each at several sizes: `scaling_tests/kernel/primitives/held_since.rs`, `primitives/opened_extent.rs`, `population_access/tests.rs`, `proof/facts/held_separation_tests.rs`, `owned_footprint_reach.rs`, and in `scaling_tests/surface/tests/scaling_tests.rs` `a_loop_does_not_plan_the_separations_a_refold_keeps` and `a_call_opens_the_folded_resource_it_borrows_from`.
- Slow: `close()` on a `contains` goal follows assumed `contains` facts from the goal's resource. It reads at most 64, then gives the usual "could not establish" message. Expansion writes one `apply(click::separation::contains_trans(...))` per link, which is existing syntax and replays without search. Scaling test: `scaling_tests/kernel/search/contains_chain.rs`. This adds an entry to `build_support/proof_search_targets.txt` and `proof_search_edges.tsv`; please review those lines.
- Fact-stable: the state a description names comes from the program state and the resources held, never from facts. Comparing bodies at a fold adds `contains` facts and changes no term. The fact-stability audit gives the same result as master. The raise-lower audit lists ten more entries, all in must-fail mdtests this adds, and all of kinds master already has: one is there on master for the same file, and the other nine are goals a failing search reaches by rewriting one pointer to an equal one, which master also mishandles on a program with no `with`.
- Failure: the existing "could not establish `separate(...)`" and missing-resource messages. `observe` of an open resource whose body is gone says "the observed resource is open and its body is not held here; observe it after its scope closes".

## What was accepted

**1. An open resource counted as separate from its own body.** Inside `with (cell(s))` the state lists `cell(s)` beside what came out of it, and the rule "two resources a state owns are separate" took them for two owners.

```c
int *get(int *s) { return s; }
void put(int *r, int *s) { }
int differ(int *p, int *q) { return p == q; }
int f(int *s) { int *r = get(s); int a = differ(r, s); put(r, s); return a; }
int run(void) { int x = 1; int a = f(&x); return a; }
```

`run` was proved to return 0. It returns 1. The full proof is `mdtests/an_open_resource_is_not_separate_from_its_own_body.md`.

**2. A separation that outlived the memory it was about.** With `resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }`, a proof could show `vec(n, d)` separate from `d[1]` while `*n` was 1, set `*n` to 2, take `d[1]` in, and still use the old fact. This happened after a `with`, after a refold of a resource with fields, and when the resource was opened before the first step.

**3. A body that a call had taken.**

```c
void hide(int *p) { }
void back(int *p) { p[0] = 2; }
int f(int *s) { hide(s); back(s); int a = s[0]; s[0] = 1; return a; }
int run(void) { int x[2]; x[0] = 1; x[1] = 1; int a = f(x); return a; }
```

With `resource r(p: int32*) { owns p[0..2]; fact *p == 1; }` open, `observe(r(s))` after the two calls stated `s[0] == 1` again. `run` was proved to return 1. It returns 2. In the same way a freed cell could be read, and a freed block compared as if it were still allocated.

## The fix

- A state's ownership partition leaves out a resource whose scope is open, and the two-owners rule reads that partition.
- Each held resource records since when it has covered the same bytes, and since when its body has not been written. A fact about it names that state, also for resources with fields and for those opened before the first step.
- A `fold` or closing scope compares the body given back with the one it opened, clause by clause. It publishes `contains` facts for each direction proved, so a write that leaves the extent alone keeps the old separations. A scope that gives back exactly the pieces it took keeps them without a comparison.
- Opening a resource withdraws the reads it lent, and closing gives them back. `observe` of an open resource needs its body held as the resource writes it.
- A call that frees a block no longer finds the block in a resource that is only listed because its scope is open.
- A call returns resources to the caller described as they were at entry.
- A call that borrows part of a folded resource opens the one resource that publishes the view, found by lookup. Before, a published view made the call look supplied, and it was refused. This also accepts such a call straight after entry, which master refuses.
- `close()` and a loop's invariants look up a separation that a refold keeps by its key, before any search.

## Correct proofs that are now refused

No checked-in proof, example or mdtest changed.

| Correct proof that is now refused | Way round, tested |
|---|---|
| Two resources swap buffers, or one is pointed at a new buffer or resized, and is then claimed separate from a third cell | Prove the claim again from the parts, right after the block: about ten lines |
| The same swap with explicit `unfold`/`fold` | The same lines, with the old buffer named `old(*b)`. If the resource has a field, the contract also needs `requires separate(memory(*n), memory(*z))` |
| Two nested `with` blocks around a call that swaps two buffers, with `separate(...)` first needed at the end | One line after the blocks: `have separate(buf(q), memory(b[2])) by { close(); }` |
| A call that `requires separate(cell(x), memory(*y))`, made while both cells are open | Open `cell(y)` first, or add `have separate(cell(x), cell(y)) by { close(); }` between the two openings |
| A pointer is changed in one `with` block and changed back in the next | Put both writes in one block. **None known** if the resource must be closed in between |
| Both arms of an `if` write inside `with` to a resource that has a field | `branch ensuring { owns r: R(n); fact separate(r, ...); }`, with the claim proved in both arms |
| `separate` claimed inside the block, after a write there | Claim it after the block |
| Any write, when a resource with a field takes its length from a cell it only views, or from an array element | Make the claim about the resource as it was at entry: `at(function.entry, r)` |
| `observe` repeated inside a block, after a call gave back part of the contents | Leave out the second `observe`: what the first one stated still holds |

## Testing

- The full gate (`scripts/check.sh`, 11,335 tests and 5 more) and Clippy pass.
- 9,242 mdtests and 195 example and integration files give the same verdicts as master.
- cJSON (33 of 33) and json-c (16 of 16) verify, with 0.36% less proof work on cJSON. They ran merged with the pending #8073 repair, because master fails one cJSON proof without it.
- Programs built to stress a scope that closes: 0 of 372 false ones accepted, where master accepts 171. Of 283 correct ones 231 verify, where master verifies 278; the 283 were picked because an earlier version refused them. In all 48 lost, resources swap buffers, or one is resized or pointed at a new buffer. Each has a tested way round that changes only the proof; for 33 it is one line. 39 of the 48 now reach a proof search that runs out of budget.
- Programs that read, observe or free through an open resource: 0 of 23 false ones accepted, where master accepts all 23. Of 19 correct ones 18 verify; the other repeats `observe`.
- Nine sets of generated programs: no false one accepted. On a further 720, master accepts 35 false ones and this accepts none; 200 correct ones verify, against 124 on master, and none is lost.
- Independent attacks: 0 of 109 false claims about calls and 0 of 360 others from the same session. On an earlier version, 0 of 1,543 false loop programs, where master accepts 78.
- The nightly suite was not run. The five slow examples the gate skips and the 13 proofs in `integrations/linux-rbtree` were run by name: with the pending #8073 repair merged in, all verify, with and without this change. Without that repair `arena`, `string-get-size`, `rbtree-insert` and `rbtree-erase` fail on master and here with the same messages.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
