Title: Stop a separation from outliving the resource it was proved about

`click verify` could use an old `separate(...)` or `contains(...)` fact about a resource after the resource had grown, or count a resource and its own opened body as two separate things. Either way it could accept a false claim. This closes three such holes, one of them open in Rust as well.

Design check
- Part: resource facts and checked execution (fast).
- Why this part: every write must decide whether a held resource's facts still apply, and every separation must know who owns the cells.
- Fast: lookups by resource occurrence, by program point, by definition name, by open scope, and by family name and arguments. A fold or closing scope reads only its own resource's body, with one lookup per clause. No fact or resource collection is scanned. Scaling tests, each at several sizes: `src/scaling_tests/kernel/primitives/held_since.rs`, `primitives/opened_extent.rs` (4, 16 and 64 clauses; 16, 64 and 256 other opened resources), `population_access/tests.rs` and `owned_footprint_reach.rs`.
- Slow (last commit only): `close()` on a `contains` goal follows assumed `contains` facts from the goal's resource. It reads at most 64 facts, then gives the usual "could not establish" message. Expansion writes one `apply(click::separation::contains_trans(...))` per link, which is existing syntax and replays with search turned off (`a_containment_chain_expands_to_one_step_per_link`). Scaling test: `src/scaling_tests/kernel/search/contains_chain.rs`. The build pins the list of search entries, so this commit adds its entry to `build_support/proof_search_targets.txt` and `proof_search_edges.tsv`; please review those lines.
- Fact-stable: the state a description names comes from the program state and the resources held, not from facts. The comparison at a fold adds `contains` facts and never changes a term. The fact-stability audit gives the same `differs` line and the same 242 `refused` as master, and no `paths:N`.
- Failure: the existing "could not establish `separate(...)`" message.

## What is lost

Some true claims that master accepts are now refused. No checked-in proof is affected.

- **A `separate` claim about a resource made while it is still open, after a write**, even one that leaves its size alone:

  ```c
  void f(int *n, int *d, int *slot, int *q) { n[0] = 1; }
  ```
  ```click
  resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
  void f(int32* n, int32* d, int32* slot, int32* q) {
      owns vec(n, d); requires n[0] == 1;
      requires slot == &d[1]; consumes d[1..2];
      requires separate(vec(n, d), memory(*slot));
      ensures 0 == 0;
  } by {
      with (vec(n, d)) { step(); have separate(vec(n, d), memory(*slot)) by { close(); } }
      step_until(function.exit); close();
  }
  ```

  Moving the `have` after the `with` works. This is nearly all of the 40 losses an independent generator found among 1,156 true programs, on an earlier version of this change.
- **A claim about a resource opened and written in only one arm of a `branch`**, first used after the join, even when the write leaves its size alone:

  ```c
  void f(struct s *p, int *x, int c0) { if (c0) { p->n = 1; } nop(); }
  ```
  ```click
  resource buf(p: struct s*) { owns *p; owns p->d[0..p->n]; }
  void f(struct s* p, int32* x, int32 c0) {
      owns buf(p); requires aligned(p, 8); requires p->n == 1;
      requires separate(buf(p), memory(*x));
      ensures 0 == 0;
  } by {
      branch { true => { with (buf(p)) { step(); } } false => { } }
      have separate(buf(p), memory(*x)) by close();
      step_until(function.exit); close();
  }
  ```

  Each arm dates its claims from a different point. The way round is `branch ensuring { fact separate(buf(p), memory(*x)); }` with a `have` of the claim in both arms. A `have` in each arm without the `ensuring` is not enough.
- **A claim about a resource that grew.** Before, the old claim stayed usable, which is hole 1. Now the fold says that the parts contain the new resource, and the claim is built from a separation of each part with `separate_star` and `separate_restrict` (`mdtests/a_grown_resource_is_separate_when_its_parts_are.md`). The fold does not say this when a named child was folded into the resource, or when its body has a `forall` clause.
- **A claim that a cell is separate from both of two resources with fields, after their buffers trade places.** Master accepts it only by the reasoning that also accepts the false claims.
- **A write inside `with` on a resource with an `if` child whose argument is read from memory**, as in `owns *n; owns d[0..1]; owns opt(d, *n);` where `opt` owns more when its argument is not 1.
- **A write inside `with` on a resource whose body has a named child**, when the separation was a precondition: `resource boxm(p) { owns *p; owns inner: vecf(p->v); }`.
- **Any write, when a resource with fields reads its length through a cell it only views** (`views *n; owns d[0..*n];`), **or by index from an array it owns** (`owns n[0..4]; owns d[0..n[2]];`).
- **A write made after a resource with fields was folded inside another one.**
- **Two resources with a named child whose buffers trade places twice**, so the claim is true again at the end.
- **Three claims made after nested or empty openings**, found by a random generator (51 of its 5,250 true claims are lost, 166 gained). The way round is to prove one more fact earlier:
  - After a `with` with no write in it, a claim that another resource is separate from the cells its body covered: make the claim inside the `with`. No program point records the open state, so nothing can name it later.
  - After `with (R(n)) { step(); with (R(m)) { step(); } }`, a claim that `R(n)` is separate from `R(m)` as it was at entry: first prove `separate(R(n), R(m))`.
  - After `R(m)` is given another buffer in a `with`, that a field of `n` is unchanged: prove `separate(R(n), R(m))` before the write.
- **A `separate` claim about a resource folded after another one was unfolded, first made at `function.exit`.** It verifies right after the fold and after the next step. Here the way round is a `have` with the same claim before the exit.

Except where another way round is given, the proof can name the earlier state: `separate(at(function.entry, l), memory(*z))` in place of `separate(l, memory(*z))`. I checked that this verifies for each of those shapes.

## The three holes

**1. A resource with fields, refolded after its length changed.** #7927 made a fact about a resource say which state's resource it means, but only for resources without fields.

```c
void put(int *n, int *d) { d[1] = 9; }
void f(int *n, int *d, int *slot) { *n = 2; put(n, d); }
int go(int *n, int *a, int *s) { *n = 1; *s = 4; f(n, a, s); return *s; }
int run(void) { int n; int a[2]; n = 1; a[0] = 3; a[1] = 4; return go(&n, a, &a[1]); }
```

With `resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }`, `run` could prove `result == 4`; it returns 9. The proof showed `v: vec(n, d)` separate from `*slot` while it covered one element, unfolded it, set the length to 2 and refolded it. The new `v` covers `*slot`, but the old fact still applied.

**2. A resource without fields, opened by `with`.** `with (vec(n, d)) { ... }` leaves the resource listed in the state beside its open body. A write to the length inside the scope did not end the separations proved before it. The same `f` gets through this way without unfolding anything.

**3. An open resource and its own body.** Inside `with (cell(p))`, the state lists both `cell(p)` and `*p`. The rule "two resources a state owns are separate" counted them as two owners, so `separate(cell(p), memory(*p))` could be proved, though they are the same cell. This needs no write.

## The fix

- A fact about a resource with fields now names the state it was proved in, as #7927 does for the others. The plain spelling keeps working across a write while the resource stays folded and held, provided its body owns every cell its extent is read from.
- The record of how long a resource has covered the same bytes now follows open scopes. While a resource is open, any write ends the stretch, except a write to a local whose address is never taken. A new stretch starts when the scope closes.
- Opening a resource remembers the body it exposed. A `fold` or a closing scope compares the body given back with it, clause by clause, and publishes `contains` facts between the resource before and the resource now for each direction proved. So a write inside the scope that leaves the extent alone keeps the old separations, and one that grows the resource does not. A fold that grows a resource says instead that its parts contain it.
- An opening inside a loop body, a child opened inside its parent, and a local declared in a loop body no longer end a resource's record. A parent opened several times in a row compares through every opening of its child. An opening that no program point can name publishes no fact of its own, but the enclosing body is still compared through it.
- A separation of two owned resources can also be read from an earlier state the claim names, when both were held and folded there.
- A state's ownership partition marks the resources that are open, and the two-owners rule does not count a marked one.
- "Its body owns every cell its extent is read from" is now also decided through `match` arms and named children, once per definition. Without this, any write would end every separation of a list or tree.

## Existing proofs that changed

None.

## The last commit

"Close a containment by following the contains facts a fold gives" stands alone and can be left out. Without it, `contains(l, x)` is lost when `l` is opened and folded again. The three holes stay closed either way, and no `separate` claim depends on it. Of the generated true `contains` and `separate` programs, 310 of 1,748 need it, and master accepts 220 of those. In an independent set of 1,499 true programs, about two thirds of the newer ones about `contains`, 83 need it and master accepts 37 of those. The way round without it is to write `apply(separation::contains_trans(...))` by hand. It runs only for a `contains` goal about a named resource that nothing earlier closed. On 14 existing mdtests that do not need it, instruction counts change by between -0.08% and +0.03%.

## Testing

On master `1682ba26c5`, with Charon and the C++ exporter present:

- With the last commit: the full gate passes (11,236 unit tests, the mdtests and the example projects), and Clippy is clean.
- Without the last commit: all mdtests and the example projects pass, and Clippy is clean. Of 11,233 unit tests 11,231 pass and 2 reached their 30-second limit on a slow machine: `rewriting_a_widened_word_keeps_the_replacements_signedness_conversion` and `standard_library_theorems_are_proved_by_their_own_entry_point_3`. Both pass alone, in the same time as on plain master.

- Fact-stability audit: no new failures. Raise-lower audit: 7 new `differs` lines, all in four must-fail tests (`a_separation_does_not_hold_in_an_open_resource_a_loop_writes`, `a_separation_does_not_outlive_a_write_in_an_open_resource` and its C++ twin, `a_separation_does_not_outlive_a_write_to_an_open_local`). They are goals these tests expect to be refused.
- Generated programs, compared with master `758d79d459`: 0 of 690 false ones accepted, where master accepts 343 (24 of the 690 are also refused with the claim left out, so they show nothing). Of 4,077 true ones, 710 that master refuses now verify and 156 that it accepts are now refused: 77 `separate` and 77 `contains` claims about both of two swapped buffers, and 2 of the named-child shape.
- Repeated openings: 0 of 250 false programs accepted (master accepts all 162 of those compared with it), and all 218 true ones verify.
- A second, independent set on this base: 0 of 3,962 false claims accepted, where master accepts 168. 53 true claims that master verifies are lost and 506 are gained.
- Two more independent sets accepted no false claim, on earlier versions of the series.
- A set that swaps and grows buffers far more often: 0 of 179 false claims accepted (master accepts 52), and 63 of 82 true claims that master verifies still verify. The 19 lost are nearly all of the kinds listed above.
- Nightly tests were not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
