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

## If lane 5's fix lands first

`instance-moments-on-lane-5.patch` is the same three commits for master
`7cd2653e01` with lane 5's `443d0b9f7a` merged in. It applies there with `git am`
and gives tree `b64b9fd472`. Both changes put an instance's last value behind one
pointer; here the marks of open members join lane 5's `PastHoldings`.

`../with-lane-5/` has seven false programs that combine an open `with` scope
with bytes a call left unwritten. All are refused. `c_l_mem` is true and verifies.

## Newest version, not finished

`instance-moments-shape-b.patch` is five commits for master `86e7443cde`, tree
`f94e63705e`. It adds the struct-extents fix and reads a claim about an earlier
point from the state it names. It still refuses true claims about a resource
that was open while something else was written, so it is not ready to merge. Only
the related scaling tests have been run on it, not the full checks.

## Complete series

`series-on-master-758d79d459.patch` is six commits for master `758d79d459`, tree
`920fae01c7`. It has the struct fix, claims about earlier points, and writes made
while a resource is open. It replaces every patch above and
`../shape-a/prototype.patch`. The full checks are still running.
