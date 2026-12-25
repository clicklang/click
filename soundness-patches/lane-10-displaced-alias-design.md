# Finding memory under a pointer at a constant distance

Working note; no code implements it. Sizes and costs are estimates.

Problem. With `p == z + B`, a call through `p` leaves the caller holding
`p[0..30]`. A lookup of `z[B+2]` starts from `z`'s address class; the range is
filed only under `p`'s, so the access is refused.

Design check
- Part: resource index and equality graph (fast)
- Why this part: every access selects its owner there
- Fast: root and distance by class; one covering-interval query by root
- Slow: not touched
- Fact-stable: no lowering reads it
- Failure: the present `missing resource fact` refusal

Proposal. Keep, per address class, a root class and a constant byte distance to
it (union-find with offsets), as the graph does for whole memory blocks.
Pointer parameters share one block and differ by a symbolic offset, so that
mechanism does not reach them.

- Filed: each range with constant bounds, once, under its root, its bounds
  shifted by the distance. Names and resource facts do not change.
- Lookup: logarithmic in the ranges filed.
- Equality learned later: the smaller group moves, each entry shifted. Over a
  history an entry moves about log n times. Forks share the stored maps.
- Contradictory distances: keep the first. Whether to record a contradiction
  is open.
- Not covered: symbolic distances and symbolic bounds.
- Provenance: only full pointer equality joins classes, never an equality of
  addresses alone.
- Risk: value and separation checks must ask the same distance question, or
  an access is allowed whose value is not known afterwards. That is the limit
  of the change on this branch: after `p[1] = 7`, `z[11] == 7` is not proved.
- Scaling tests: other names, other ranges, equality chains, late equalities
  on both sides, sibling branches; hits and misses.
