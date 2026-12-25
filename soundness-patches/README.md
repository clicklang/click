# Where row 335 stands

- `0001` to `0003`: the change, on lane 5's final 8fafa18727. Apply with `git am`.
- `merge-c39b9971b1.diff`: how the two conflicts with master c39b9971b1 were
  resolved (neighbouring additions, both kept).
- `row-335-pr.md`: the pull request text. Still the one for the old base.
- `old-443d0b9f7a/`: the first two patches on lane 5's older head, gated there.

Done on 8fafa18727: the 18 tests of `verified_call_initialization_tests`, and the
targeted sets in `attack-335/`. Still to do: the wide sets, lane 2's set, the gate
with Charon, Clippy, both audits, compiling the merge.

Build each worktree in its own target folder: Cargo mixes up shared ones.
