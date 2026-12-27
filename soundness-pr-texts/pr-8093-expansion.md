# Ask no more of a written-out call than of a searched one

Since #8093, the expansion of some proofs was refused though the proofs verified: a call that may write memory no clause names, made beside a live view, was asked to prove an abstract owner separate from that view. With search on, the owner is left out, because the caller holds the owner and the view as parts of one state. With search disabled the whole write bound was asked for.

Both routes now use one rule. It leaves out an abstract owner held beside memory the caller holds only as views, and an instance that owns no memory. Everything else in the bound must still be proved separate.

This repairs six of the files that newly failed in the nightly expansion audit: `a_call_given_abstract_owners_keeps_a_cell_of_a_range`, `a_loop_calls_with_an_abstract_owner_beside_a_view`, `an_element_read_before_a_call_is_read_again_after_it`, `cpp_class_resource_state_lent_as_const`, `cpp_class_subclass_inherits_a_method_it_keeps`, `cpp_class_template_object_state`.

```text
Design check
- Part: checked execution of a call (fast)
- Why this part: the requirement is stated by the call step itself, with search disabled.
- Fast: visits each part of the call's own write bound once; an instance's definition is found by binary search on its name; whether the borrows protect only views is remembered and re-asked for what changed. `a_written_out_abstract_owner_call_ignores_kept_cells_and_views` measures the call beside 4 and 16 unrelated owned or viewed cells.
- Slow: unchanged
- Fact-stable: no lowering change
- Failure: names only the part still to be proved, e.g. `separate(list(q), memory(p[0..n]))`
```

Tests: six mdtests with search disabled. Three are accepted (one and two abstract owners, an authority, a C++ `const` object). Three are refused: a list given with an abstract owner, an instance that owns a cell, and a call given the owner of a cell that is lent out.

Not run: the nightly suite. The expansion audit was run on the six files.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
