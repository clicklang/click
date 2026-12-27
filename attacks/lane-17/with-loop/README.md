# A loop pass that gives away a cell of an open `with`

`wrong-answer/badn.click` verifies `ensures result == 5` on master d5098900f2. Built with `main.c`,
which implements `put` and `get` as their contracts say, `f` returns 7.

Inside `with (cell(p)) { ... }`, a loop pass may consume `*p` and return to the loop head without it.
The code after the loop still owns `*p`, although the callee does too. Outside a `with`, or after
`unfold`, or with `owns *p;` on the loop, the same loop is refused: "loop state join changes resource
ownership".

- `open-head/`: small variants. `w_branch`, `w_if`, `w_in_maint`, `w_in_maint_br`, `k_pair`, `k_elem` and
  `k_nested` verify on master and must not. `j_*` (no loop), `k_owns`, `plain_*` are refused.
  On fcac6ca99d a loop written directly in the `with` is accepted as well: `with_*`, `w_arm`,
  `w_match`, `w_outer`, `v_cond`, `v_cont`, `v_maintain`.
- `by-hand/`, `generate.py SEED COUNT DIR`: the wider attack on fcac6ca99d. `F_*` and `X_*` must be
  refused, `B_*` and `T_*` are true; `L_*` are true but may be refused.

- `on-the-fix/`: written against 5366558b4a: aliases, binders, nested and folded copies. Only `ok_*` may verify.
- `generate-modes.py SEED COUNT DIR MODE`: the same generator with the loop in a proof `if` in a `with`,
  in no `with`, or between `unfold` and `fold` (`with`, `plain`, `unfold`).
