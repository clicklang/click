# Free the names a block had before a store that may have missed its cell

A pointer read from a cell stayed usable after its block was freed, when a store to other memory came between the read and the free and that memory was folded up again at the free:

```c
int *x = b->p;
c->n = 1;       /* c->n is in a resource of its own */
free(b->p);
return x == 0;  /* was accepted: x is a freed pointer */
```

When a block is freed, Click walks back from the cell the block's pointer was read from, to find the values it held before. It went past a store only when the memory held at the free showed the store and the cell apart.

The names found only refuse uses, so the walk now stops only at a store shown to have written the cell. What was held is no longer needed for this, and the code that collected it is removed. The gap was listed in `docs/concepts/undefined-behavior.md`; that line is gone.

```text
Design check
- Part: the memory walk that names freed blocks (fast)
- Why this part: every free has to mark the older names of its block, also where a proof does not ask
- Fast: per store looked back over, one comparison of the store's place with the cell, from the store's own step; at most 16 steps back, as before. No scan of held resources. Scaling test `names_before_stores_beside_a_cell_are_found_in_bounded_work` at 2, 32 and 128 stores
- Slow: no change
- Fact-stable: no term changes; facts are read only to decide which pointers count as freed, which can only refuse
- Failure: the existing refusal, "use of a pointer into a freed allocation"
```

**Changes to existing scaling tests.** `a_call_that_frees_reads_only_what_it_consumes` no longer measures the memory held before a freeing call, since it is no longer collected; the bounds on the other two parts are unchanged. In `names_before_stores_beside_a_cell_are_found_in_bounded_work` the check "nothing held, so no names" stated the old rule; it is now "the store wrote the cell, so no names".

**Newly refused although correct.** A store overwrites the cell at an index that equals the cell's only by arithmetic (`x = a[i]; a[k] = y;` with `i <= k` and `k <= i`), a call frees `a[i]`, and `x` is used afterwards, known to be another block only by `a[i] != y`. `have k == i by { close(); }` before the call makes it verify. Nothing is lost where the function owns what `x` points to.

**Still accepted, as documented.** A pointer that contracts move from one folded box to another and that is freed through the second.

**Checked.**

- The fast gate passes (11,710 tests), and so do the scaling tests (2,669), before the last merge of `master`; Clippy and `rustfmt` pass on this head.
- 1,769 everyday programs: no verdict differs.
- About 2,300 random programs with boxes, on earlier builds of this change: one correct program is newly refused. `master` refuses it too without the unrelated store.
- About 6,900 more programs that free through boxes, on this change together with a follow-up to it: no wrong one is newly accepted.
- 688 `design/` and `examples/` files give the same result as an earlier `master`.

**Not run.** The nightly suite and the fact-stability audit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
