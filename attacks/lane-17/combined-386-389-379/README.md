# Rows 386, 389 and 379 together

`combined.patch` is three commits on master `2f7de7ae88`. Apply it with
`git am`; the resulting tree is `bfd2970ed40c4f47727b6b1a8529c61094d7595a`.

**Status: not gated yet.** `pr-text.md` is added once the gate has passed.

1. *Do not count an open resource beside its own body* (rows 386 and 389):
   lane 12's `ec1d7abe9b`, with the conflict against master's `free` change
   resolved.
2. *Publish what a resource contains when its scope closes*: brings back
   `contains(R, part)` after a scope that held a call or a write.
3. *Return resources to the caller as it was at entry* (row 379). It replaces
   `../row-379/exit-caller.patch`, which lost a proof with a `have` between two
   folds after the exit.

Known limits, still refused though true:

- `contains` or `separate` claimed inside a scope after a call in that scope,
  even a call given none of the open resource.
- A resource opened inside the scope, then claimed separate from the open one.
