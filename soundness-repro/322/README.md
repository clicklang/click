# 322: facts about a moved value outlive a call that receives its container

`moves_in` / `moves_out` (PR 7905). Checked on f4a1995cec. Every directory
verifies with exit 0 and its claim is false when the program runs.

| Directory | Command | Click proves | The program returns |
| --- | --- | --- | --- |
| `rust` | `click verify --locked vecs.click` | `go()` is 5 | 7 |
| `c-stale` | `click verify main.click` | `go(p)` is 5 | 7 |
| `c-freed` | `click verify main.click` | `go()` is 0 | 1 (gcc -O0, glibc) |
| `c-freed-address` | `click verify main.click` | `go()` is 0 | 1 (gcc -O0 and -O2, glibc) |

The Rust version has no user-written externs: its assumptions are the Rust
core contracts alone. `plain` in it is a true control. The C runs use empty
bodies for `put` and `take`, which satisfy both contracts.

The caller keeps the contents and the allocation of a value it moved into an
abstract owner. A later call that receives that owner may take the value out
and change or free it, and nothing ends those facts. Replacing the two words
with `consumes` and `produces` in the C versions gives a refusal.

`c-freed` compares a freed pointer, which is itself undefined; Click refuses
that comparison after a plain `free`. `c-freed-address` compares addresses
saved as integers, so the program is defined and its result depends only on
whether the allocator reuses the address.
