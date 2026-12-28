# Read a resource body's computed argument as its plain arguments are read

```text
Design check
- Part: resource lowering (fast)
- Why this part: folding a resource evaluates its arguments, and a computed argument was refused there where a plain one was read.
- Fast: one read of each cell the argument names that is still owed, by the evaluation a plain argument already uses. `a_fold_reads_a_quotient_of_a_kept_cell_beside_unrelated_resources` measures 34 units for that read beside 4, 16 and 32 unrelated resources.
- Slow: not touched
- Fact-stable: facts only discharge the obligation that the cell was written; the term lowered does not change. `scripts/audit.sh fact-stability` reports 0 failing before and after.
- Failure: "could not evaluate member N of composite", as before
```

A correct program was refused when a loop wrote any cell of an open resource whose argument uses `/` or `%`:

```
resource box(p: int32*) { owns *p; owns p[1..2]; owns tok(p[1] / 2); }
```

After a loop that writes only `p[0]`, folding `box(p)` said "resource `tok` argument 0 has unresolved obligations". The same resource with `owns tok(p[1])` was accepted.

An argument with `/` or `%` is evaluated as a specification, which owes that each cell it reads was written unless the state still caches the cell's value. A loop drops those cached values. A plain argument goes by the storage and the clauses held instead, and a resource body's computed argument now does the same.

Still refused: a cell that may be unwritten, a read of another state such as `old(p[1])`, and a signed division that may overflow (the least value by -1). A zero divisor is, as before, not refused here: the quotient then stands for some fixed value, and opening the resource doesn't show the divisor nonzero. A contract's own clause must still state `defined(...)` for what it reads.

The loop still needs `invariant p[1] == old(p[1])`, as it does for a plain argument, because a loop without an effect clause may change every cell it owns. Without it the message is now "missing resource fact `tok((p[1] / 2))`".

The set of reasoning choices had used all its 16 bits, so it now has 32.

Testing: three new mdtests (one accepted, two refused) and the scaling test above. `scripts/check.sh`, `cargo clippy --all-targets -- -D warnings`, the cJSON and json-c proofs, and the fact-stability and raise-lower audits showed no regression before the latest merge with master. An independent attack with 5,427 more programs found no false one accepted and no correct one lost. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
