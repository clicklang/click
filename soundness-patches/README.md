# Where row 335 stands

- `0001` to `0005`: the change, on lane 5's final 8fafa18727. Apply with `git am`.
- `merge-with-master.diff`: how conflicts with master 0395733bd6 were resolved,
  and one line the merged tree needs that git does not report.
- `row-335-pr.md`: title and text of the pull request.
- `old-443d0b9f7a/`: the first two patches on lane 5's older head, gated there.

`../attack-335/` holds the program sets. Lane 2's set is in `attacks/lane-02/` at
e16bc126da.

Build each worktree in its own target folder: Cargo mixes up shared ones. The gate
needs `CARGO_BUILD_JOBS=2` on a 16 GB machine.
