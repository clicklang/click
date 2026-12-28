# Explicit writes to the equality graph

**Accepted.** Give each reasoning scope a graph that grows by admitting
premises and registering terms. Fork from a context with the right
premises. Keep the original graph and all of its facts intact.
The kernel separates address registration from class lookup. Sharing
more state between scopes remains a separate step.

## Design check

- **Part** — Fact store and resources, both fast.
- **Why here** — Even an expanded proof must look up the live occurrence
  that supplies a memory access.
- **Fast** — Resolve the local handles for the selected addresses into
  a `PreparedQuery` and select the
  [supplier bucket](../src/kernel/primitives/memory_equality_index/symbolic.rs)
  by footprint class and ownership mode. Visit only the requested terms
  and changed entries. Measure preparation and lookup separately.
- **Slow** — Search, expansion and proof syntax stay unchanged.
- **Fact stability** — Lowering keeps the original address. Equality can
  help check the access without changing that address.
- **Failure** — Distinguish an unprepared term from an empty footprint
  bucket. The former requires preparation. The latter leaves other indexed
  supplier checks available. Neither result proves disjointness.

## Two ways to extend a scope

**Admit a justified premise** through the fact context that owns its
evidence. An equation proved by a local read belongs to that child scope.

**Register a term and its definitions** in the receiving graph. This may
intern nodes, merge classes by congruence and advance the resource index.
Retained read definitions can also advance the graph's input history.
They come from the producer of the read and add no hypothesis.

Give lookup only the prepared coordinates and matching index. Rust's
`&self` alone doesn't enforce this boundary.
[`register_address`](../src/kernel/equality_graph.rs) registers read
dependencies, links the address to its affine representative and returns
a `RegisteredAddress`. Only this handle can be passed to `address_class`.
The lookup can cache a class root for the current merge epoch. Dropping
that cache must leave every answer unchanged.

## Preparing a memory range

[`MemoryQuery::register`](../src/kernel/primitives/memory_equality_index.rs)
prepares the base, start and end and uses their handles to build the
footprint in the same graph.

1. Prepare each distinct address once, including the selected offset parts.
   Keep its graph-local handle. A range starting at its base can reuse that
   handle even when the range has a symbolic end.
2. Register the [footprint application](../src/kernel/equality_graph/terms.rs)
   directly from the two endpoint handles. This is still a write.
3. Apply pending class changes to the matching resource revision.
   `QueryCoordinates::resolve` reads the current roots into a
   `PreparedQuery`. Registering the end can change the start's representative.
4. Pass only the resolved footprint class, ownership mode and supplier
   index to the exact footprint lookup. The consumer still checks live
   ownership, coverage, permission and provenance. Knowing an address after
   a resource was consumed does not make it available again.

Other supplier checks can still prepare a new spelling on demand. For
example, `sole_joined_start_supplier` registers the single-index spelling
of a composed start before selecting its address bucket. This operation
can change the graph. Neither the prepared footprint lookup nor an
address class lookup performs this preparation.

## Forks and reuse

Keep the [scope rules](../docs/internals/verifier-design.md#enforced-search-access).
Fork the graph and its resource indexes together. Siblings can assign the
same number to different terms. Transfer resource changes to the receiver,
never class numbers. A restricted judgment starts with only its permitted
premises. A join can extend a common ancestor with the justified result.

For example, [loop segment evaluation](../src/kernel/loops.rs) evaluates
the base, start and end in order. Carry the prepared context forward
between pure expressions. Admit only the newly available facts and
[eligible obligations](../src/kernel/reasoning/path_facts.rs). Stop at an
effect or a change in permitted evidence. Keep private read equations out
of the shared prefix.

A child with no new premises can still register a term later. Making
`CallerGraph::clone` share its `Arc` would let writes through `&self` reach
the parent. Before deferring copies, ensure both admission and registration
give the writing branch private state, including writes from a resource
producer.

## Regression tests

- Use `ADDRESS_CLASS_REGISTRATIONS` to catch duplicate endpoint registration,
  including when base and start coincide. On one prepared view, repeat
  both hits and misses. Require zero registration calls, new nodes, unions
  or input records during lookup.
- In [`prepared_footprint_tracks_branch_merges_and_live_ownership`](../src/kernel/primitives/memory_equality_index/cell_tests.rs),
  register ranges at `p` and `q`, with a supplier only at `p`. Admit
  `p == q` in one child. A query at `q` should find that supplier only
  there. Consume it and check both the old and new resource revisions.
- In `prepared_footprint_lookup_is_read_only`, hold the request
  fixed and grow same-base ranges and unrelated allocations independently
  through 16, 64, 256 and 1,024. Measure deterministic work and persistent
  map visits for preparation, hits and misses. Keep the existing
  [cell](../src/scaling_tests/kernel/primitives/memory_equality_index/cell_tests.rs)
  and [symbolic](../src/scaling_tests/kernel/primitives/memory_equality_index/symbolic/tests.rs)
  controls and verify the same example proofs without extra instructions.
