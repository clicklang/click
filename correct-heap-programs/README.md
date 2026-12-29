# Correct heap programs with field resources

Correct C programs, each with a verified proof attempt, for comparing two `click` builds.
A program that the first build accepts and the second refuses is a loss.
This branch is test data for the soundness work. It is not meant to be merged.

Every helper has a verified body. The only outside functions are `malloc` and `free`.
Some proofs fail on every build; those programs say nothing.

| Script | Programs |
|---|---|
| `random_programs.py FROM-TO` | random straight-line and branching callers, by seed |
| `loops.py`, `mkl.py`, `dm.py` | loops; loops that allocate through a helper; loops that call `malloc` |
| `more.py` | two members in one owner; growable buffers |
| `helpers.py` | the helpers alone |
| `red.py` | cause A: optional member, contract through the field only (`x1`-`x7`) |
| `red2.py` | cause B: write to a block, then a helper frees it (`z*`; `w*` are ways round) |
| `dm.py`, `dm2.py` | row 12: a new block stored on each pass |
| `nofield.py` | A and B with the field taken out |

    RUST_MIN_STACK=8388608 python3 random_programs.py 10000-12400 OLD,NEW '' 330 > out.txt
    python3 summary.py out.txt 200
    python3 asan.py 5      # compile and run every 5th random program under AddressSanitizer

`lib.py` holds the resource kinds and helpers, `gen.py` the random generator. The generator
tracks which block each pointer names and emits only legal uses.
