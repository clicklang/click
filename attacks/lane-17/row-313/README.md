# Rows 313, 346 and 348: what a separation of a resource means later

`instance-moments.patch` is three commits. It applies with `git am` on master
`86e7443cde` (#7959) and gives tree `baeb8814d9`:

1. row 313: separations of resources with fields;
2. rows 346 and 348: resources opened by `with`;
3. held lists and trees keep their separations across writes to other cells.

`pr-text.md` is the proposed pull request description, with the test results
for this version and its known limits.

The version before this one (tree `390081558c`) made one unit test overflow its
stack. The marks of open resources now sit behind a pointer the resource
context already had. Nothing else differs.

`later-step/` has false programs that got past the first version of commit 1.
`../row-346/` and `../row-348/` have false programs that master accepts and this
version refuses.
