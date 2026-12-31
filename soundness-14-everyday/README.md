# Everyday pointer programs

`gen.py` writes 1,769 programs meant to be correct to `everyday/<name>/`. `run.py`
verifies each with every `click` binary it is given and lists the ones on which
they differ (exit code 0 is accepted). Both use the current folder:

    python3 gen.py
    RUST_MIN_STACK=67108864 python3 run.py /path/to/click-old /path/to/click-new > out

`lost-on-master.txt` names the 66 that master 953374e019 accepts and master
a8944eca49 with pull request 8316 refuses. `programs/` holds those 66.

In each, a resource says by a `fact` that its block starts where another
object ends (`o->r + 1 == o->p`), or ends where another starts
(`o->p + 1 == o->r`). After the block is freed, a pointer to that other object,
which the caller still holds, is refused as freed. The program verifies with
the `fact` moved into the function's `requires` (tested on
`neigh0-estore-savedr-cmp`). One program of each family was read by hand.
