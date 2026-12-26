Title: Return a function's resources to the caller as it was at entry

`click verify` could accept `ensures separate(buf(p), memory(a[0]))` although `buf(p)` owns `a[0]`.

```c
void f(struct s *p, int *a) { nop(); while (1) { nop(); break; } nop(); }
```

The proof opens `buf(p)` before the first step, with `p->d == a` and `p->n == 1`, and closes it again.

At a function's exit, Click puts the returned resources beside what the caller kept. It worked out what the caller kept from the state the body's execution began in. A resource opened before the first step is already open in that state, so its body counted as something the caller kept. The exit state then listed both `buf(p)` and `*p`, `p->d[0..1]` as separate owners, and `close()` read a separation from that.

The exit now uses the state the function was entered in, which the checked execution already keeps.

Two things depended on the old state and change with it:

- **A scope still open at the exit.** With `with (buf(p)) { step_until(function.exit); have ... }`, the exit handed `buf(p)` back at the `have`, and closing the `with` then folded the leftover body a second time. The exit now waits until the scopes opened before it have closed. This also accepts two true shapes that master refuses: a `with` opened after a step, and two nested ones.
- **Cost for resources with many indexed slots.** The exit now also walks the memory steps such an opening recorded, and `invalidate_iterated_facts` judged every cell of a recorded run. At 100,000 slots that runs out of the `close()` budget, as it already does on master when a step comes before the opening. The walk now stops once no fact is left to judge, which drops the same facts. The exit costs 805 units at 1,000 and at 100,000 slots.

## What stays open

These false forms also use the hole of rows 313, 346 and 348, and master accepts them until that fix lands:

- two buffers swapped inside `with (buf(p)) { with (buf(q)) { ... } }`;
- a single `with (buf(p)) { step(); }`, with nothing between it and the exit.

## Tests

- `mdtests/an_exit_does_not_keep_a_body_opened_before_the_first_step.md`: the false claim above. Master accepts it.
- `mdtests/a_scope_open_at_the_exit_gives_its_resource_back_once.md`: scopes still open at the exit. Master refuses two of its three functions.
- `seeded_guard_cells_are_read_only_while_a_fact_is_left_to_judge`: the walk's work at 64 to 4,096 slots.

Design check
- Part: checking a function's exit (fast).
- Why this part: it corrects which state the exit reads; it adds no reasoning.
- Fast: no new scan. An existing walk over a recorded run now stops early; scaling test above, sizes 64 to 4,096.
- Slow: not touched.
- Fact-stable: no lowering is changed. TO FILL IN: audit result.
- Failure: the claim stays open and is reported as `ensures separate(...)` failed.

## Testing

On this commit (tree aa6c054490), against master 1a66d52592:

- Unit tests with `fast-gate`: 11,235 of 11,238 passed. The other three reached their 30-second limit on a loaded machine: two in `raise_lower_audit` and `standard_library_theorems_are_proved_by_their_own_entry_point_3`. Run alone they pass in 20 to 28 seconds; an earlier master (1682ba26c5) takes 24 to 29 on the same machine.
- All mdtests and all example projects pass.
- Clippy fails on `src/surface/proof/driver/claims.rs:4001` (`u32::try_from` on a `u32`), which is on master and not changed here.
- 1,766 attack programs: the same results as master.
- 1,530 generated programs that swap, grow and refold buffers: one changes, a false claim that is now refused.
- Expanded proofs replay for seven programs with a scope open at the exit.
- TO FILL IN: the other generated sets and the raise-lower and fact-stability audits.
- Not run: the nightly suite and cJSON.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43LMvRHJGcx4yU2eeo3
