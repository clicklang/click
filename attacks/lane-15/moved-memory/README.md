# Moved memory: programs that look for a value kept too long

Small C programs with a Click contract each. A caller writes a cell, a call
hands memory back (`produces`, `moves_out`), and the claim is that the cell
still holds a given value. Each false claim has a true neighbour of the same
shape, which shows that the proof script reaches the claim.

They were written to attack the last two commits of #7907
(`35e395b245..fe0938d349`). They are test inputs, not fixtures: every file says
`expect: pass`, and the index says whether the claim is true.

## Run

```sh
python3 gen.py out/a     # 1,940: the caller keeps the cell, or gives it to the call
python3 gen2.py out/b    # 975: the cell is moved away and handed back; checked callees
python3 gen3.py out/c    # 44: records and blocks reused, split arrays, byte views
bash run.sh path/to/click out/a verdicts.tsv
```

The generators are deterministic. Each writes `index.tsv`: name, then 1 for a
true claim and 0 for a false one. `run.sh` runs one process per program (`J=4`
for four at a time) and prints how many true and false claims verify.
`gen3.py` reads `gen2.py` from its own directory.

A name is `place.how the call gets the cell.what it returns.shape.claimed value`
in set a (`k2` to `k5` are variants of one proof script), and
`place.moves_in or consumes, and output clause.what it returns.call in between.claimed value`
for most of set b. Output clauses: 0 `moves_out box(g)`, 1 `produces box(g)`,
3 `produces *g`.

## Results

2,372 false claims and 587 true ones. `results-*.fe0938d349.tsv` holds the exit
status of `click verify` per program at that commit (0 verified, 1 refused).

| Commit | False claims that verify | True claims that verify |
|---|---|---|
| master 7cd2653e01 | 62 | 400 |
| 35e395b245 | 42 | 400 |
| fe0938d349 | 42 | 412 |

- The 20 that only master accepts: `moves_in box(g)`, then
  `produces box(result.p)` with `ensures result.p == g`.
- The other 42 are row 322, in `row-322/`: a call that owns the stash runs
  between `moves_in` and `moves_out`. `row-322/counterexample.c` is a C
  implementation of those contracts; it prints 99 where 10 is proved. When the
  call in between only `views` the stash, the same claim is true
  (`inter_view_*` in set c).

## Limits

- True claims that are refused are mostly proof scripts that do not fit the
  shape. No true neighbour gets through for an allocation-returning call in a
  branch, or for an allocation-returning wrapper whose callee rewrites the cell,
  so the false claims there show little.
- `realloc_kept.10` (free, then allocate, beside a kept cell) is true and refused.
- No C++, Rust or nested structs.
