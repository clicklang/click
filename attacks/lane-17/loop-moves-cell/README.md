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
