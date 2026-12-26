# Where row 335 stands

Merged as #8007. The follow-up for `memcpy` is the branch
`claude/soundness-03-copy-refills-lost-bytes`, with its text in
`copy-refills-pr.md`.

- The change itself is the branch `claude/soundness-03-row-335-on-pair`
  (8dfc3c10f2), on #8003.
- `row-335-pr.md`: title and text of the pull request.
- `on-8fafa18727/` and `old-443d0b9f7a/`: the same change as patches for lane 5's
  older heads.

`../attack-335/` holds the program sets. Lane 2's set is in `attacks/lane-02/` at
e16bc126da.

Build each worktree in its own target folder: Cargo mixes up shared ones. The gate
needs `CARGO_BUILD_JOBS=2` on a 16 GB machine.
