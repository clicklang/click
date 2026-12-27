# Keep memory owned under an equal name after joins and loop exits

Design check
- Part: resource lookup and resource publication (fast)
- Why this part: every read and write selects its owner here, so a missing index refuses correct proofs
- Fast: frames are keyed by resource revision, and the earliest registered revision by input. A lookup walks only the changes since the nearest registered revision. Tests: `a_lookup_applies_missed_changes_once`, `a_lookup_of_an_unregistered_input_does_not_read_its_history`, `an_admitted_composition_answers_under_an_equal_name` (4 to 256 parts), `opened_bodies_are_filed_once_beside_an_unrelated_composition` (32 to 2,048 held parts, 8 to 32 bodies, 16 to 256 parts per body)
- Slow: not touched
- Fact-stable: this changes which owner a lookup finds, not how terms are lowered. The raise-lower audit shows one more `differs` line, from a new test
- Failure: unchanged; an access with no owner is still refused with the missing resource

**Please review:** this adds one producer to `build_support/search_boundary.rs`. Admitting a composition fact registers its addresses in the graph that receives it. It is not reachable from a lookup, it reads a composition in full once, and later ones file only their changes.

#8073 made each equality graph own its memory indexes and removed the synchronization after each tactic. A graph that received a resource revision nobody had registered in it then found resources by written name only. With `owns *q` and `p == q`, a write to `*p` could be refused after a branch, a fold with a proof, a loop exit or an unfold.

- A lookup applies the changes since the revision its graph holds and registers the result.
- A loop exit applies the body's exchange to the enclosing frame's own resources.
- A composition fact registers its addresses in the graph that receives it.
- An accepted step applies its equalities once in the receiving graph.
- A fold or unfold at function exit publishes its change to the facts the next one starts from.

Known loss: a read of `c->w` across `free(m)`, with only `b->w` viewed and `c == b`, verifies on master and is refused here, as it was before #8073. It needs two neighbouring viewed fields, another field owned under the equal name, and a `free` in between. Viewing `c->w` directly, or rewriting `c` to `b`, proves it.

Because proofs get further, some false programs that master refuses early now reach soundness gaps that are already open on master. Each one found is refused by a separate pending fix; this change adds no wrong rule that we know of.

Tested: all 33 cJSON files verify (32 on master) and all 16 json-c files; `scripts/check.sh` and Clippy on the head of both PRs; all nightly scaling tests on the same code, none newly failing. The rest of nightly was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
