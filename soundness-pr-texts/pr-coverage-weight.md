# Keep coverage facts from choosing a pointer class's name

```text
Design check
- Part: the equality graph's coverage index (fast)
- Why this part: it repairs that index's own registration
- Fast: removes one registration of each range end and two weight updates per coverage fact; no new read. Scaling tests: coverage_of_equal_pointers_is_selected_by_place (4, 16 and 64 facts), coverage_through_an_equal_pointer_ignores_aliases_of_the_address
- Slow: none
- Fact-stable: no lowering changes
- Failure: unchanged
```

`rbtree_size_insert_mirrored_double_rotation.click`, which only the nightly verifies, stopped verifying after #8139:

```
missing pure fact, required evidence: defined(node->rb_right)
```

#8139 files each coverage fact by the place of its range. To do so it registered both ends of the range and added weight to their block. Weight decides which name represents a class of equal pointers. In this proof the class of `p->rb_left` and `node` became represented by `node`.

A read's initialized bytes are looked up under the written name, the storage name and that representative. The cell is filed under `p->rb_left`, so `node->rb_right` no longer found it.

The index is only a hint, so it now registers no range end and adds no weight. Its cost stays bounded: a range moves only when its block joins one at least as heavy.

This only restored a lost proof. Looking up initialized bytes still depends on which name represents the class; that is older than #8139 and not changed here.

Regression: `coverage_facts_do_not_change_the_name_a_pointer_class_is_represented_by`.

`scripts/check.sh` and Clippy pass on 863f9079ae. The failing proof verifies, and all 199 `.click` files under `examples/` give the same result as before #8139. So do another 1,630 files, including every nightly mdtest and `design/`. The nightly Rust tests, including expansion, were not run on this commit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
