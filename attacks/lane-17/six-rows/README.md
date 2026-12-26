# Rows 313, 346, 348, 386, 389 and 379 as one change

`six-rows.patch` is four commits on master `31f1eb2458`. Apply it with
`git am`; the resulting tree is `c18802244664f2d6d8fae6d4cc00a39beee5302d`.

**Status: builds with its tests, not gated yet.** The new mdtests give their expected results.

1. to 3. The combined patch of `../combined-386-389-379` (rows 386, 389, 379).
4. *Keep a resource's separations only while it covers the same memory* (rows
   313, 346 and 348). It uses `held_partition` from the first commit. The
   comparison at a fold or closing scope is in
   `src/kernel/primitives/opened_extent.rs`.

`../closed-scope-set/run.sh` gives 225 of 279 correct programs and 0 of 372
false ones accepted.
