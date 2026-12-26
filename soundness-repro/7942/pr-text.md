**Title:** Count a whole write of an unwritten value of unknown size

Click refused correct functions that fill an unwritten value whose size it does not know:

```rust
pub fn put<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; }
```
```
fn put<T>(p: &mut Option<T>, y: Option<T>) {
    consumes uninitialized(*p);
    produces *p;
}
```

This verified before #7942. That change stopped eight written bytes from standing for the whole value, which was right, but then no store cleared what the clause had left unwritten.

Two writes now count as whole:

- A store of a `T`, when all of that `T` is exactly what one clause left unwritten.
- A call that `produces *p`, when `*p` is all of a declared local or parameter. Before, a local that one call took and another refilled stayed unwritten.

Neither counts a partial write. Bytes taken after the write, a write on one path only, and a write to another value are refused as before.

## What stops verifying

Nothing that we found. 277 sidecars under `examples` and `design/charon-trial` keep their verdicts, and so do the gate's tests.

These true programs were refused before this change and still are:

- A generic struct filled field by field: `p.x = 1; p.y = y;`.
- A value whose bytes are handed back in two pieces.

## Size

Source: 3 files, +52 −8. Tests: +117. It builds on #8009.

## Tests

- `a_whole_store_fills_an_unwritten_rust_value_of_unknown_size`: four programs that verify and five that are refused.
- `a_value_handed_back_whole_reads_only_its_own_unwritten_objects`: scaling, with 4, 32 and 256 unwritten objects elsewhere.

No existing test was changed.

## Checks

On 6256276f6d, on master 72dfa1815d:

- Gate, with Charon: all 11,229 tests passed.
- `cargo clippy --all-targets -- -D warnings` and formatting: clean.
- 210 programs that write, take and refill a generic value, through a pointer and in a local: no false one is accepted.
- #8009's 50 claims: the same verdicts as without this change.

On 3a8c09e635, an earlier head with the same change, compared with its base 26c96f1b80:

- Fact-stability audit, three runs of each: the same `differs` (1) and `refused` (242) lines.
- Raise-lower audit, three runs of each: the same 128 failures, none new.
- Work: +19 of 8.7 million on 22 Rust examples and trials, and +0.3% to +0.4% on a function that refills 4 to 32 generic locals.
- Time: 0.4% to 2.4% more than the base over the same 22 in three comparisons. The base differed from itself by 0.1% and 2.4%.

On 13095ed58b, an earlier head with the same change, compared with its base 88986c6660: the 277 sidecars have the same verdicts.

Not run: the other nightly suites.

## Design check

- Part: memory (fast).
- Why this part: a store and a call's effect decide which bytes are written.
- Fast: a store looks up its own address among the recorded unwritten clauses, and only when the value's size is unknown and something is unwritten. A produced clause looks up its own block, and visits only that block's unwritten objects. Scaling tests: the new one, and `a_length_only_the_facts_bound_is_checked_by_direct_lookups` for the clause lookup.
- Slow: not touched.
- Fact-stable: reads no facts. The audit is unchanged.
- Failure: the existing "has not initialized every byte of it".

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
