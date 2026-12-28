# Opening a resource writes no byte an open index may leave unwritten

`click verify` accepted this function, which returns a byte nobody wrote:

```c
void join(unsigned char *p, unsigned char *x, int i) { }
```

with `requires x == p + i; requires i == 1; consumes p[0..1];
consumes uninitialized(x[0..1]); produces p[0..2];`, and a proof that folds and
unfolds a resource owning `p[0..2]`. Written `x == p + 1`, it was refused. It
was also accepted when the facts only bound the index:
`consumes p[0..i]; consumes uninitialized(p[i..2]);` with `0 <= i and i <= 1`.

## Cause

Unfolding names every cell of an owned range, and a named cell counts as
written. A cell was left unnamed only when a stated equality placed it exactly
in unwritten storage. An unwritten object at an index of the same pointer was
passed over.

## Change

Naming now asks the question a returned range already asks
(`range_may_meet_unwritten_object`): a cell stays unnamed unless the facts show
every unwritten object on its pointer apart from it.

An unwritten object still owned beside the resource being opened is apart from
it by ownership, so `consumes two(p); consumes uninitialized(p[n..m])` still
opens with nothing known about `n`. For an object of unknown length, the clause
that left it unwritten must still be held whole.

## Known loss

A few correct programs stop verifying. In an independent test, 13 of 1,368
correct programs from one generator were lost, and none of 305 from another.
All 13 have one shape: an unwritten range starts at a variable, the opened
resource lies beside it, and only written bytes are read. An example is
`requires i == 0; requires j == 2; requires k == 5; consumes
uninitialized(p[i..j]); consumes p[j..k];` with a fold of `p[2..5]` and a read
of `p[2]`. The refusal is a read of uninitialized storage. In 10 of them the
start's value is known, as here.

## Tests

- `mdtests/a_fold_does_not_write_a_byte_at_a_known_index.md`
- `mdtests/a_fold_does_not_write_bytes_from_an_unknown_index_on.md`
- `mdtests/an_unfolded_range_is_written_beside_unwritten_bytes_at_any_index.md`:
  two correct programs that keep verifying.

`scripts/check.sh` (11,401 + 5) and Clippy with warnings denied passed before the latest
merge with master.
The nightly suite wasn't run.

```text
Design check
- Part: naming a resource's cells when it is opened (fast)
- Why this part: the cells it names decide what counts as written
- Fast: the unwritten objects on the range's block, as before; for each, the
  indexed spellings of its address and keyed owner lookups. No new scan and
  no new scaling test
- Slow: nothing
- Fact-stable: facts only keep a cell unnamed, as they already did
- Failure: "has not initialized every byte of it", or a read of uninitialized storage
```

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
