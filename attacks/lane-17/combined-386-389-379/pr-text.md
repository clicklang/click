Title: Do not count an open resource beside its own body

`click verify` could accept false `separate(...)` claims about a resource that is open in a `with` block, or that was opened before a function's first step.

```c
int differ(int *p, int *q) { if (p == q) { return 1; } return 0; }
int f(int *n, int *d, int *slot) { *n = 2; return differ(slot, slot); }
```

`vec(n, d)` owns `*n` and `d[0..*n]`. With `*n == 1` and `slot == &d[1]`, the write grows `vec(n, d)` over `*slot` while it is open. Click still used the separation from before the write, and proved that `f` returns 0. It returns 1.

## The three commits

1. **Do not count an open resource beside its own body.** While a scope is open, its head no longer stands beside the resources held in its body. What stood beside the head when it was opened is kept only until memory changes.
2. **Publish what a resource contains when its scope closes.** Closing a scope now publishes `contains(R, part)` for each part it folds, so claims that rested on the old rule still have a source.
3. **Return resources to the caller as it was at entry.** The exit worked out what the caller kept from the state the body started in, where a resource opened before the first step is already open. It now uses the state at entry. A resource whose scope is still open at the exit is returned once that scope has closed.

## Correct proofs that no longer verify

- `separate(R, memory(*z))` for a `*z` that the function does not own, after a scope on `R` that contains any write, even one that cannot change what `R` covers. Owning `*z`, or claiming it of `at(function.entry, R)`, works.
- `contains(R, memory(*z))` required at entry and claimed after such a scope. No way round is known.
- `separate` or `contains` claimed inside a scope after a call or write in it. Close the scope and claim it in a new one.
- A resource opened or folded inside a scope, then claimed separate from the open one.
- `contains` of part of a range after its size was written. Use `contains_trans`.

The fix for rows 313, 346 and 348 is meant to restore most of these. Those rows stay open here: this change still accepts false programs that use them.

## Tests

13 new mdtests cover the false claims and the shapes that must keep working. `an_open_head_is_separate_from_its_siblings_without_a_scan` and `seeded_guard_cells_are_read_only_while_a_fact_is_left_to_judge` check that the work does not grow with unrelated state. `docs/concepts/resources.md` describes the new rule.

Design check
- Part: resource checking at scope open, scope close and function exit (fast).
- Why this part: it corrects which resources these steps treat as held together. It adds no search.
- Fast: the open scope's head is looked up by its own key, and closing publishes one fact per part folded. An existing walk over a recorded run now stops once no fact is left to judge. Scaling tests are named above; the second covers 64 to 4,096 slots.
- Slow: not touched.
- Fact-stable: no lowering is changed; the audit gives the same failures as master.
- Failure: the claim stays open and is reported as `could not establish separate(...)`.

## Testing

On master 480d04b0b0:

- Unit tests with `fast-gate`: 11,259 of 11,261 passed. Two reached their 30-second limit: `standard_library_theorems_are_proved_by_their_own_entry_point_3` and `rewriting_a_widened_word_keeps_the_replacements_signedness_conversion`. Run alone they pass in 18 to 27 seconds of CPU time, the same as on master.
- All mdtests and example projects pass. Clippy passes.
- 1,766 attack programs: the same results as master, except one that exhausts its work budget on both and also reached my 60-second limit in this run.
- Generated programs: no false program is newly accepted.
- Raise-lower audit: four new `differs` lines, all in two new mdtests whose claim is refused. Master reports the same two shapes when it refuses such a claim.
- Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
