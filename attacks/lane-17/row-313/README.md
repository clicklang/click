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

For master `1a66d52592`, replacing every patch above and
`../shape-a/prototype.patch`:

1. `series-on-master-1a66d52592.patch`: nine commits; tree
   `7d4a730202`. Closes rows 313, 346 and 348.
2. `contains-chain-on-top.patch`: one optional commit on top, tree `bba36e7148`.
   It keeps `contains` claims about a resource that is opened and folded again.

The struct fix is not in it: master has it from #7990. `pr-text.md` has the pull
request text with the known limits.

`generators/` holds `gen6.py` (swaps in loops, blocks, calls and branches),
`gen7.py` (children and repeated openings) and `gen8.py` (`gen6` with `contains`).
`gen10.py` opens one parent two to four times in a row.
Names with `FALSE` must be refused. Run `python3 gen6.py`, then
`python3 run.py <click binary> g6 out.tsv 4`. `open-scope/` holds lane 26's
three lost shapes and their ways round.

`grown-parts/gen.py` writes claims about the `contains` fact a fold gives when a
resource grew: `BAD` ones leave out a part and must be refused. `guard_1_ok` is
refused, because no fact is given for a body with a `forall` clause.

`branch-arm/gen.py`: lane 20's loss, a resource written in one arm of a `branch`.

`lost-claims/`: the true claims lane 20 found lost on code that swaps and grows
buffers, sorted by cause, each with a repair that verifies.
