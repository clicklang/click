`click expand` on adler2's `compute` wrote a call it could not read back:

```
before: statement(7).call(adler2::Adler32::compute::CHUNK_SIZE, 0).result
        "`statement(7)` calls `adler2::Adler32::compute::CHUNK_SIZE` 0 time(s)"
after:  statement(7).call(0).result
```

Since #7869 a call selector prints the function's Rust path. A method's path leaves out the module of its `impl` block (here `algo`), so it read back as another function. An operator method's path, `<T as Trait>::m`, did not parse at all. Seven nightly `charon_adler2_*_compute_tools_recheck_original_contract` tests failed.

A call is now named only when its path carries the whole name. Otherwise expansion writes its position, `call(j)`, which Rust sidecars already use and which C++ selectors already fall back to. Expansions still contain no importer names, as #7869 requires.

`charon_a_library_call_is_selected_as_a_diagnostic_prints_it` also failed, because `holder.click` changed under it. It now puts the selector into `put`'s own proof; its assertions are the same.

Design check
- Part: raising and printing source selectors (slow: expansion output)
- Why this part: the text expansion writes must name the same call when read back
- Fast: no new fact or state read. The rule reads the function's name once. The position counts earlier calls of the same statement, or of the function for a call outside any written statement, as `call(j)` already did. No scaling test added.
- Slow: no search and no budget; expansion writes `call(j)`, which is existing syntax
- Fact-stable: no facts are read
- Failure: unchanged

Size: +143/-17, about 66 added lines of code, the rest tests.

Tests, before the last merge of master (that merge is left to CI):
- `cargo nextest run --lib --features fast-gate`: 11,008 pass, including two new tests.
- Nightly `rust_import` tests matching compute_tools_recheck, library_call_is_selected, owned_generics, generic_container, owned_options, expan, replay, selector or box_field: 105 of 105 pass, including the eight that failed.
- Expansion audit over every Rust sidecar under `design/charon-trial`, `design/adler32/project/adler2` and `examples`: 2,132 sites pass, including all 131 of adler2's `helpers.click`. Four claims fail, as they do without this change: `generic-structs/cells.click:42`, `vec-values/vecs.click:28`, `result-errors/errors.click:10`, `inclusive-ranges/inclusive.click:62`. Four partial fixtures don't verify on their own, so they have nothing to expand.
- Raise-lower audit over the same files: 47 of 15,512 facts fail, with the same records without this change.
- Not run: the rest of nightly, and the fact-stability audit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
