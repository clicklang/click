# Rows 313, 346 and 348: what a separation of a resource means later

`instance-moments.patch` is three commits. It applies with `git am` on master
`86e7443cde` (#7959) and gives tree `390081558c`:

1. row 313: separations of resources with fields;
2. rows 346 and 348: resources opened by `with`;
3. held lists and trees keep their separations across writes to other cells.

The full run on this version is in progress. The results in `pr-text.md` are for
commit 1 alone, on an older master.

`later-step/` has false programs that got past the first version of commit 1.
`../row-346/` and `../row-348/` have false programs that master accepts and this version
refuses.

Known to be refused though true: writes to an element, or to a local, while a
resource with fields is open, and writes to an element while one without fields
is open. Name the earlier state: `separate(at(function.entry, v), memory(*y))`.
