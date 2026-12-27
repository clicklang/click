# Row 403: a new block that Click cannot see

**The hole.** #8079 made Click refuse `q == n` when `n` is a new block and `q`
may be a pointer kept from a freed one. It missed a new block hidden in a
resource, read out of one by a call, or replaced in a loop. With a hidden block,
Click proved that a complete program returns 7; `gcc -O3` returns 1.

**The fix.** Click now remembers that a hidden new block may exist. From then
on, a pointer that a call returned or that is read from changed memory counts
as possibly new, and comparing it with a pointer Click knows nothing about is
refused.

**What it costs.** No repo file changes result (9,508 checked). It refuses some
correct code that compares pointers around calls and loops; the tables below say
how much. About 3,000 false programs written to attack it found no hole in the
rule. A gap the docs already describe stays: a stale pointer compared with a block that
isn't new.

## What each part buys

The first part closes the hole. The others only accept more correct code, and
you could stop after any of them. Sizes are lines added to the verifier, without
tests and docs.

| part | lines | accepts |
|---|---|---|
| 1. The rule | 230 | code where nothing is folded across the call, or a simple resource is |
| 2. Straight-line calls | 245 | `q = b->p; tick(); q == b->p` with `b` in a folded resource of any shape; loops whose calls return no block |
| 3. `if` | 41 | the same with the call in an `if`: `if (n) { tick(); }` |
| 4. Loops | 89 | the same with the call in a loop that doesn't list `b`'s resource |

Measured on programs written to stress this rule, not typical code:

| up to part | 92 correct variants of an unrelated call | 750 correct random programs | 750 false random programs accepted |
|---|---|---|---|
| none (master) | 85 | 622 | 123 |
| 1 | 75 | 519 | 0 |
| 2 | 81 | 559 | 0 |
| 3 | 83 | 584 | 0 |
| 4 | 83 | 584 to 588 | 0 |

Part 4 shows little there, because most loops in those sets are written in a way
it doesn't help. In programs about loops alone it raises the correct ones
accepted from 51 to 81; master accepts 165, but also 251 of 252 false ones,
where part 4 accepts none.

On another tester's broader sets, not aimed at this rule, all four parts together
lose 4 of 2,528 correct programs, 0 of 1,569 about lists, and 0 of 659 others. In
those 4, a loop frees its own `malloc` block and a pointer passed in is then
compared with a local.

## Correct code it refuses

| refused now | way round |
|---|---|
| `h->next == q` after lending the list `h` | `views q->next;`, unless `q` may be in the same list |
| a local that a loop with `malloc` assigns, compared after it | `invariant z == p;` |
| `b->n == q` after a call that keeps `b->n` equal | read `b->n` into a local before the call |
| a pointer in a box kept folded two resources deep across the call | read it, or compare, before the call |
| a pointer in a folded box, after a loop with no `owns` list, or one that lists the box, and whose calls own an abstract resource | list only what the body uses: `owns token(0);` |
| a pointer in a folded box, after more than 16 calls, `if`s and loops | leave the box unfolded across them |
| a pointer loaded into a local inside a loop that makes a block | compare before the loop; no other way found |
| an array element, `a[0]`, after a loop that lends `a[1]` | compare before the loop; no other way found |
| `q = b->p; if (n) { tick(); s = c->p; } d = s == q;` | compare inside the arm, or read `c->p` before the `if` |

Three options, not done:

- A loop with no `owns` list is the ordinary way to write one, and its box still
  counts as changed. Click could treat it as listing what the body's calls take.
- `tick(); while (i < 2) { nop(); i = i + 1; } q == b->p` is refused, because a
  loop that makes no block doesn't record what it left alone. It looks like a
  small fix; untried.
- Past 16 calls the message could name the limit. Today it is the ordinary one
  for this rule, which doesn't.

**Still open.** The same comparison inside a function that is only given the two
pointers is row 401, a separate choice. A new block stored in an array and read
back at an unknown index (`a[k] == q`) is row 405. One narrow form stays accepted:
a contract that says a new block starts exactly at an address the caller passed
in, such as the end of its own block (`ensures result == t`).
