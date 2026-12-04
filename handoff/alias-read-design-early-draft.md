Design check: reads name their cell by the pointer as written; alias equalities become side facts

- Part: Memory, which is memory resolution. It is in the fast part. It runs on every program read and on reads under resources.
- Why this part: the change moves work out of term construction and adds no reasoning. Every read already runs the alias ladder, so the slow part cannot take it.
- Fast, per read:
  - Index and key: unchanged. The ladder keeps its existing keyed lookups:
    - `exact_pointer_aliases(pointer)` and `exact_pointer_offset_aliases(pointer)`, keyed by the read's address;
    - `recorded_equality_class_view(index)`, keyed by the `Int32Scaled` index operand;
    - `run_slots_equal_to_load`, keyed by run and pointer;
    - `pointers_proven_equal_for_memory_resolution`, memoized per pair.
  - What changes is what a hit does. Today a hit replaces the read's cell, so the term names the stored cell (for example `binder0+16`). After the change, the term names the cell at the address as written, at the version point the assumption-free walk selects, and the hit adds one side fact `read == stored value`.
  - No new collection is visited. These lookups are existing alias-list enumerations, already in the ledger. This change neither widens nor indexes them, and says so.
  - Scaling test: `src/scaling_tests/kernel/reasoning/memory_resolution/alias_read_side_fact_tests.rs`. It measures deterministic work and the number of paths a read yields.
    - Unrelated input: 1, 4, 16 and 64 unrelated held cells and binders.
    - Related input: an alias star of 1, 2, 4 and 8 spellings of the read pointer.
    - Expected: work is flat in unrelated input and no worse than today in the star size, the path count is 1 at every size, and one side fact is added per hit.
- Slow: none.
- Fact-stable:
  - Facts read during lowering: the exact pointer equalities, index equality classes and proven-equal pairs listed above.
  - None changes the term. Each only discharges the read's permission obligation (the pointer is owned through the alias, which the rule allows) or adds the `read == stored` side fact.
  - Pointer distinctness that lets a read skip a write is N's split-then-refuse, not this change. Fact-free, the read splits into cases, and distinctness facts only refuse a case.
  - Run `scripts/audit.sh fact-stability` before and after:
    - expected: the 298 examples version-alias `differs` and Q's 233 mdtest ones go to 0;
    - reported: any change in `refused` and `paths:N`.
- Failure:
  - With no fact-free cell and no alias hit, the read is refused as today: it needs ownership of the cell, or `p == q`.
  - A proof that needed the stored value finds it in the e-graph through the side fact, and its failure names the read term as written.

Cases, by group

1. 195 rows, binder vs variable. There is no split. An exact alias is an equality, not an undecided aliasing question, so the read stays one path, named `load(p+16 @ v)`, with the side fact `load(p+16 @ v) == load(binder0+16 @ v)`, or the stored term.
   - The number of cases is bounded by the walk, not the facts. Cases come only from cells the fact-free walk cannot decide, as in N's design, and a resource-held cell is decided by its base and offset.
   - So the number of binders adds no cases. The scaling test checks this.
2. 49 rows, entry-cell fallback. Today, fact-free, these fall to the `Entry` cell at the written address. With facts, the alias lands on the held cell.
   - After the change, the term is the read at the written address, at the version the assumption-free walk selects. That is the `Entry` read here, because nothing was written at that address, and an undecided write would split under N.
   - The alias hit adds `entry read == held cell value` as a side fact, and also discharges the permission to read.
   - So the facts no longer choose a fallback. The term is the same with or without facts.
3. 29 rows, index class (`a[k]` while `a[i]` is held, with `k == i`). This is exactly the rule's own example: the read stays `a[k]` over the region's state, and the e-graph relates it to the stored `a[i]`.

Expected corpus breaks: not yet measured. A prototype on the 9c audit build would measure them before any PR.
- Risk: places that compare terms structurally rather than through the e-graph. These include:
  - fold argument matching against model binders in the rbtree size/insert/rotate proofs;
  - `close()` premise matching on the binder spelling;
  - the resource tracker's matching of a written value to a resource field.
- Where a check fails only because it compares spellings without consulting the e-graph, that is the tool's defect and gets fixed in the tool. The rbtree proofs keep their text.
- Proof text changes only if a proof states the binder-spelled read by name, as in `have load(binder0+16) == ..`, which raises from today's term. Those `have`s would raise as `p->f` spellings.
- Stop condition: more than 5 corpus items breaking means stopping and reporting, grouped by message.

Ownership: this is one mechanism with N's split-then-refuse.
- N owns program and volatile reads in `memory_loads.rs`, which covers undecided aliasing, splitting and refusing.
- This change covers proven aliases one layer down: the ladder in `memory_resolution.rs`, the alias-selected writes in `memory_history.rs`, and `cell_source.rs`.
- W's equal-cell-scan side-fact variant is the same shape for the equal-cell scan. The three should land on one side-fact constructor.
