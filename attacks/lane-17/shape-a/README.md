# Shape A: a write while a resource is open (prototype, not for merging)

`prototype.patch` applies on `22d56797b2` (the series in
`../row-313/instance-moments-shape-b.patch`). It adds 347 lines and has not been
reviewed or put through the full checks.

When a resource closes, the prototype compares the body given back with the body
the opening exposed. If each range and child covers what it did, it publishes
`contains` facts between the resource before and the resource now. Lowering
does not change.

`true/` holds true programs and `false/` false ones. The prototype refuses every
false one. It still refuses `true/t_list_contains_*`: a `contains` fact learned
by opening a list is not carried to the refolded list.
