# A loop pass that moves a cell into another resource

`wrong-answer/wrong.click` verifies `ensures result == 5` on master d5098900f2. Built with `main.c`,
whose functions do what their contracts say, `f` returns 7. It uses no `with`.

The loop head owns `buf(h)` and `*p`. A pass calls `attach(h, p)`, which consumes `*p` and gives back
`buf(h)` with `h->d == p`, so `*p` is now inside `buf(h)`. The pass is taken to return both, and the code
after the loop owns `*p` twice.

`variants/` has smaller cases. `move_call*`, `move_owns` verify on master and must not.
`noloop` and `noloopw` are the same calls without a loop and are refused.

`other-joins/` tries the same move at every other join: branches, `ensuring` blocks, proof `if`, early
returns, `switch`, loop exits. Only `lp_for`, `lp_views` and `rng`, all loop back edges, verify wrongly on
master; the `ok_*` programs are correct. `cpp/` and `rust/` are the same loop in C++ and Rust, and also
verify wrongly.

`variants/v_other` was first listed as correct and is not: its loop head owns `*p`, the pass gives it away,
and `i <= 1` alone does not rule out a second pass.

`two-passes/` runs every loop twice and also leaves another named resource changed, so that both ways the
back edge compares are tried. Only `ok_*` may verify; `ok_unf_buf` leaves the resource unfolded and is refused
on master, and so is `ok_brk`, whose exits hold different things.

- `pieces/`: generators (`SEED COUNT DIR`) for a loop whose passes split, fold, swallow and give back parts
  of one range, at known and unknown indexes. `X_` must be refused; `T_`/`U_` are correct (`U_` ends folded).
- `records/`: the same with structs that have padding. `ok_copy_k*` and `ok_swrs_kb` verify on master and were
  lost by da04d06b6f; cc75516239 verifies them again.
- `changing-length/`: the range's length changes in the pass. `grow_n*` verify and are correct: a declared
  range keeps the length it had at the loop's entry, and the `gu_*` programs that use more are refused.
- `match-otherwise/`: the move inside proof `match` arms and before a loop's `break`, `return` or `otherwise`. All
  refused except the control `ok_m`.
