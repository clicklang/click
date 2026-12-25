# Where row 335 stands

- `row-335.patch`, then `row-335-pair.patch`: tested, on 443d0b9f7a.
- `row-335-pr.md`: the pull request text for both.
- `wip/`: both rebased onto lane 5's bbdd8f52d9, a head lane 5 has dropped. Two
  conflicts are resolved in it. Tried on 13 targeted sets only, no gate.

To do:

1. Rebase onto lane 5's cad0f7f92e; start from `wip/`.
2. Accept a function that loses `p[0..2]` in a call and borrows
   `uninitialized(p[2..4])`. The call's clause is `q[a..b]`, so the loss is
   probably recorded with no known end, as in `V2T_lb`. Not checked. Add an
   mdtest for it, and one for a true overlap (`p[0..3]` lost), which must fail.
3. Run the gate, the audits and the program sets again, and update the PR text.

Both audits with the pair on 443d0b9f7a show the same failures as the base.
Build each worktree in its own target folder: Cargo mixes up shared ones.
