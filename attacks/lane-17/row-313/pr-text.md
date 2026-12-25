Title: Stop a separation from outliving the resource it was proved about

`click verify` could use an old `separate(...)` or `contains(...)` fact about a resource after the resource had grown, or count a resource and its own opened body as two separate things. Either way it could accept a false claim. This closes three such holes, one of them open in Rust as well.

Design check
- Part: resource facts and checked execution (fast).
- Why this part: every write must decide whether a held resource's facts still apply, and every separation must know who owns the cells.
- Fast: lookups by resource occurrence, by program point, by definition name and by open scope. No fact or resource collection is scanned. Scaling tests: `src/scaling_tests/kernel/primitives/held_since.rs`, `population_access/tests.rs` and `owned_footprint_reach.rs`, each at several sizes.
- Slow: no new search.
- Fact-stable: the state a description names comes from the program state and the resources held, not from facts. The audit has the same single failure as master.
- Failure: the existing "could not establish `separate(...)`" message.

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
- A state's ownership partition marks the resources that are open, and the two-owners rule does not count a marked one.
- "Its body owns every cell its extent is read from" is now also decided through `match` arms and named children, once per definition. Without this, any write would end every separation of a list or tree. A clause that owns a whole struct, `owns *p`, counts as owning each of its fields.

## Existing proofs that changed

None.

## Known limits

These true claims were accepted before and are now refused. No checked-in proof is affected.

Carrying a separation past one of these. The repair is to prove it before the write, and to name that earlier state in later claims, as in `separate(at(function.entry, v), memory(*y))`, or to state the separation of the memory itself, as in `separate(memory(d[0..*n]), memory(*slot))`:

- a write to a local while the resource, one with fields, is open;
- a write to an element, or one that stores the same length again, while the resource is open;
- a write to a local while the resource is folded inside another one, which is then unfolded;
- any write, when the resource's length is read through a cell it only views;
- any write, when the length is read by index from an owned array, as in `owns p[0..4]; owns d[0..p[2]];`.

Naming an open resource inside its own scope: `with (vec(n, d)) { have separate(vec(n, d), memory(*q)) by close(); }`, while also owning `*q`. The repair is to prove it before or after the scope, or to name the memory inside it, as in `memory(*n)` or `memory(d[0..1])`.

## Testing

Fifteen new mdtests: eleven must-fail and four must-verify. New scaling tests cover the open scopes, the marked partition and the per-definition judgement.

RESULTS PENDING: every check is being rerun on 120abfcdbb. The numbers below are from the version before it (686a2fc0f7).

On master 86e7443cde:

- Gate mdtests and examples pass.
- Unit tests: 11,122 of 11,122 pass.
- All 1,210 mdtests listed in `tests/mdtests.rs`, nightly ones included, give their expected verdicts, and the five nightly examples verify.
- `click audit fact-stability`: 1 failure, the same one as master.
- `click audit raise-lower`: 211 failures, against 204 on master. The 7 more are all in four of the new must-fail mdtests. When `separate(vec(n, d), memory(*slot))` is refused, the proof search's rewritten goals about `slot` do not lower back exactly. Master fails the same way, with the same raised and lowered forms, on two small programs where it refuses such a claim. No other name changed.
- linux-rbtree: all 15 sidecars, `check-insertion.sh` and `check-augmentation.py` pass.
- Clippy fails on five lines this change does not touch, in `tests/rust_import/generic_layouts.rs` and `src/surface/tests/expansion_tests.rs`.
- Adversarial programs: the false claims written against each hole, in C, C++ and Rust, are refused, and the true twins written beside them verify, apart from the known limits above.
- Bitcoin Core: the 15 sidecars that need no generated files verify, as on master.
- cJSON: 31 of 31 pass on the version before the last one, which differs only in where one field is stored.

Not run: the full expansion audit, the nightly library and command-line tests, the other Bitcoin Core sidecars, and json-c. A C loop inside a `with` scope is untested in the adversarial programs that try it: neither master nor this version accepts any proof script we tried for one.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
