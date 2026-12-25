Title: Name the state a separation of a resource with fields describes it in

#7927 made a `separate(...)` or `contains(...)` fact about a resource say which state's resource it means, but only for resources without fields. A resource with fields, refolded under the same name after its length changed, still kept its old separations. This let `click verify` accept false claims.

```c
void put(int *n, int *d) { d[1] = 9; }
void f(int *n, int *d, int *slot) { *n = 2; put(n, d); }
int go(int *n, int *a, int *s) { *n = 1; *s = 4; f(n, a, s); return *s; }
int run(void) { int n; int a[2]; n = 1; a[0] = 3; a[1] = 4; return go(&n, a, &a[1]); }
```

With `resource vec(n: int32*, d: int32*) { field tag: int32; owns *n; owns d[0..*n]; }`, `run` could prove `result == 4`; it returns 9. The proof showed that `v: vec(n, d)` is separate from `*slot` while it covered one element. It then unfolded `v`, set the length to 2 and refolded it. The new `v` covers `*slot`, but the old fact still applied.

## The fix

The rules #7927 set for resources without fields now also apply to resources with fields. A fact about one whose extent is read from memory names the state it was proved in. The plain spelling keeps working across a write while the resource stays folded and held, provided its body owns every cell its extent is read from.

A resource inside another one, whose own length changed, is covered too.

## Design check

- Part: resource facts and checked execution (fast).
- Why this part: every write must decide whether a held resource's facts still apply.
- Fast: the lookups #7927 added, by resource occurrence and by program point, and one lookup of the resource's definition by name. The two scaling tests in `src/scaling_tests/kernel/primitives/held_since.rs` now also run with resources with fields, at 16, 64, 256 and 1024 of them.
- Slow: no new search.
- Fact-stable: the state a description names comes from the program state and the resources held, not from facts. The audit has the same single failure as master.
- Failure: the existing "could not establish `separate(...)`" message.

## Existing proofs that changed

One line in `mdtests/cpp_record_pointers.md`: a separation is proved before the step to the function's exit instead of after it. No C and no contract changed.

## Known limits

The two kinds of true claim that #7927 stopped proving for resources without fields are now also refused for resources with fields:

- a separation of a resource that is folded into another resource, carried across a write to a local, and unfolded again. The proof can name the earlier state, as in `at(function.entry, v)`. A contract can state the separation of the memory itself, as in `separate(memory(d[0..*n]), memory(*slot))`, which survives the write. With no write between the fold and the unfold, the plain spelling still works;
- a separation of a resource whose length is read through a cell it only views, carried across any write. The proof can name the earlier state or state the separation of the memory itself.

No checked-in proof is affected by either.

## Testing

Five new mdtests: four must-fail and one must-verify. Master accepts three of the four false claims. The fourth, `a_viewed_resource_is_not_separate_from_another_view.md`, is already refused and pins that refusal without string literals.

On master f9b0b5d7d7, before the commit was moved unchanged, apart from dropping a version number, onto master 8d5895c64e:

- Gate mdtests and examples pass.
- Unit tests: 11,114 of 11,114 pass.
- All 1,210 mdtests listed in `tests/mdtests.rs`, nightly ones included, give their expected verdicts, and the five nightly examples verify.
- `click audit raise-lower` over the repository: 135 failures, the same 135 by name as master f9b0b5d7d7.
- `click audit fact-stability`: 1 failure, the same one as master.
- linux-rbtree: all 15 sidecars and `check-insertion.sh` pass. `check-augmentation.py` fails on `erase_bridge` and `erase_repair`, as on master.
- Adversarial programs: 12 false claims that master accepts are newly refused. Another 1,766 programs give the same results as on master.
- Clippy, on that master, fails on five lines this change does not touch, in `tests/rust_import/generic_layouts.rs` and `src/surface/tests/expansion_tests.rs`.

On master 8d5895c64e: it builds, the five new mdtests and the changed one give their expected verdicts, and the 12 false claims are refused.

Not run: the full expansion audit, the nightly library and command-line tests, and the cJSON, json-c and Bitcoin projects.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
