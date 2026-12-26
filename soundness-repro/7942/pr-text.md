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

On 3a8c09e635, on master 26c96f1b80:

- Gate, with Charon: 11,214 of 11,215 passed. `charon_core_methods_verify_against_their_library_contracts` timed out at 30 s with the machine busy; alone it passes in 12.1 s.
- Clippy and formatting: clean.
- 210 programs that write, take and refill a generic value, through a pointer and in a local: no false one is accepted.
- #8009's 50 claims: the same verdicts as without this change.

On 13095ed58b, an earlier head with the same change, compared with its base 88986c6660: the 277 sidecars have the same verdicts.

Not run: the nightly suites, the fact-stability audit, and a speed comparison.

## Design check

- Part: memory (fast).
- Why this part: a store and a call's effect decide which bytes are written.
- Fast: a store looks up its own address among the recorded unwritten clauses, and only when the value's size is unknown and something is unwritten. A produced clause looks up its own block, and visits only that block's unwritten objects. Scaling tests: the new one, and `a_length_only_the_facts_bound_is_checked_by_direct_lookups` for the clause lookup.
- Slow: not touched.
- Fact-stable: reads no facts.
- Failure: the existing "has not initialized every byte of it".

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43JQqE8jNdXmyY7HBat
