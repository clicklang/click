# Refuse a new block's pointer copied in halves by a loop

A loop that copies a new block's pointer as two integers left the copy looking like an older pointer, so Click accepted comparing it with a pointer that may be stale. #8141 introduced this: its parent refuses every program below.

```c
union word { int *p; int half[2]; };
x->p = m; y->p = r;                    /* m is a new block, r may point to a freed one */
for (int j = 0; j < 2; j++) y->half[j] = x->half[j];
same = y->p == r;                      /* accepted before, refused now */
```

## What it costs

**Correct programs that verify today and are refused now:** a new block's pointer is in memory, a loop copies `int`s from memory into cells picked by a changing index (`a[i] = b[i]`), and afterwards a pointer read from memory is compared with one that may be stale.

| Random correct programs that verify on master | Lost |
|---|---|
| 3,000 programs whose loops mostly move pointers | 0 of 2,163 |
| `int` stores to fields and constant indices only | 0 of 403 |
| `int` stores, some at a changing index | 123 of 403 |
| The same, with `owns` on every loop | 16 of 464 (28 others gained) |
| Half also move pointer halves | 13 of 383 |
| All move pointer halves | 23 of 373 |
| Tests and examples | 0 |

**Way round:** say what each loop writes.

```
loop { ...; owns g[0..2]; }
```

If that leaves out the cell that is compared, the loop is passed.

**Still accepted without a clause:** loops that store constants, parameters or counters that start at a constant, and loops that update a cell from itself (`a[j] = a[j] ^ c`, `b->n ^= 1`).

## How it works

- **In the loop:** an integer read from memory, or converted from a pointer, may be half of one. If the loop reads such an integer and stores integers, it may have stored a new block's pointer.
- **Pointers are left to the pointer search:** reading a pointer, from a local, a global or memory, does not count as reading part of one.
- **Where:** if every such store goes to one address in every pass, as `b->n = c` or `g[1] = c` does, the loop's step lists those cells, and a pointer read from any other cell is compared as before. Otherwise all of memory counts. A changing index is not narrowed to the range owned at its base: beside `a[0..4]` a folded resource may own `a[4..8]`, which the loop can open.
- **After the loop:** the look-back through recent stores treats an integer of any width like a single byte, unless it's a constant or a parameter.
- **Passing a loop:** the look-back also passes a loop whose stated writes are shown to miss the cell.

**C++:** eight small programs were tried. The front end refuses the ways to copy a pointer in halves, so C++ had no wrong program here, but a loop such as `g[j] = h[j]` is refused as in C, with the same way round.

## Not tried

- Rust.
- A changing index into a local array, which could be listed as the whole array.

## Design check

- Part: memory reads (fast), at the loop head and in the look-back for a new block.
- Why this part: every read of a pointer after a loop needs the answer.
- Fast: the loop's body is walked a fixed number of times, and each store's address is evaluated once, when the loop's step is made; the look-back still stops after 16 steps, and asks one more question of a loop's write ranges. Scaling tests: `asking_whether_a_loop_moves_parts_of_a_new_block_is_linear_in_the_body` (16, 64, 256 statements) and `placing_the_parts_a_loop_stores_is_linear_in_its_stores` (16, 64, 256 stores, and 16, 64, 256 unrelated owned ranges).
- Slow: nothing.
- Fact-stable: no lowering changes.
- Failure: the existing refusal, "comparison of a new allocation with a pointer that is not shown to point to a live object".

## Testing

`scripts/check.sh` passes, without the Rust (Charon) suite: Charon isn't installed where this ran. Clippy passes. All 3,134 scaling tests pass, including the nightly ones. Lowering is unchanged on the 128 mdtests about new blocks and stale pointers (`click audit fact-stability`: 0 failing, before and after). The rest of the nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
