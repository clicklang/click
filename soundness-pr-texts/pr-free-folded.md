# Let a free pass a folded resource that follows its own pointer

## Problem

A `free` must show that everything still held lies outside the block it retires. When a held folded resource reads a pointer to find part of its memory, such as `owns *p; owns inn(p->next)`, its containment facts name the state it has been held since. The check asked only under the plain name, found no such fact, and refused true programs.

## Change

Ask for the containment under the plain name and under the names that a fact made in the state before the `free` may use. Both names describe the resource as held there, so a fact found under either one is about the same memory. The refusal and its message are unchanged.

Still refused, as before: a kept folded resource that is only viewed, a resource with fields, and a second `free` beside a resource whose body only views its buffer.

## Design check

- Part: Resources (fast)
- Why this part: every `free` and `realloc` step must place each kept range outside the block it retires.
- Fast: per kept view, one containment query for each name of its one recorded owner. Scaling test `freeing_beside_held_resources_asks_each_view_of_its_own_supplier`, where every second cell's containment is named by state.
- Slow: not applicable
- Fact-stable: lowering is not touched
- Failure: unchanged; an unsettled range gets the full check and its message

## Cost

Work units for one `free` beside 4, 8, 16 and 32 such resources: 2,253, 4,353, 8,649, 17,625.

## Checks

- `scripts/check.sh --no-fail-fast`, with Charon and the C++ exporter: passed (11,240 + 5 tests). It took longer than its ten-minute budget on this machine.
- New mdtests: `a_free_beside_a_folded_resource_that_follows_its_own_pointer` passes, and `a_free_of_the_block_a_folded_resource_follows_is_refused`.
- 2,500 generated programs judged independently: none of the 1,252 false ones is accepted; 494 of 875 true ones are, against 298 on master.
- `cargo clippy --all-targets -- -D warnings` passes with `useless_conversion` allowed, which fails on a line already on master (`src/surface/proof/driver/claims.rs:4001`).

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
