# Lock programs

`locks.py DIR` writes C functions that use a modeled pthread mutex, with their proofs. On master
`d5098900f2`:

| Prefix | Programs | Verified |
|---|---|---|
| `C`: everyday correct functions | 124 | 108 |
| `W`: correct functions given only the borrowed use of a mutex | 43 | 41 |
| `S`: a caller that owns the mutex with no thread running | 3 | 3 |

`CLICK_BINS=<directory of binaries> run.py DIR FIRST OTHER` lists what `OTHER` loses against `FIRST`.

Master refuses the other 18 mostly because the proofs lack a separation, or because a loop can't
name a borrowed mutex. They can't show a loss.
