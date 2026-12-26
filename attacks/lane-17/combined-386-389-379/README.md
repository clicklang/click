# Rows 386, 389 and 379 together

`combined.patch` is three commits on master `480d04b0b0`. Apply it with
`git am`; the resulting tree is `3b46e803a937b631cbdb607fbb64df9c3fd2c70e`.

**Status: gated on `480d04b0b0`.** 11,259 of 11,261 unit tests, all mdtests,
example projects and Clippy pass; two slow tests reached their 30-second limit
and pass alone. Not yet gated on newer master, where it applies cleanly.

- `page.md`: the summary for the decision.
- `pr-text.md`: the pull request text.
- `ways-round/`: `plain_f` is the commonest correct proof this loses; `ownz` and
  `entrycl` are ways round it.

1. *Do not count an open resource beside its own body* (rows 386 and 389):
   lane 12's `ec1d7abe9b`, with the conflict against master's `free` change
   resolved.
2. *Publish what a resource contains when its scope closes*: brings back
   `contains(R, part)` after a scope that held a call or a write.
3. *Return resources to the caller as it was at entry* (row 379). It replaces
   `../row-379/exit-caller.patch`, which lost a proof with a `have` between two
   folds after the exit.

Known limits, still refused though true:

- `separate(R, memory(*z))` or `contains(R, memory(*z))` required at entry for a
  `*z` the function does not own, claimed after a scope on `R` with a write in it.
- `contains` or `separate` claimed inside a scope after a call in that scope,
  even a call given none of the open resource.
- A resource opened inside the scope, then claimed separate from the open one.
