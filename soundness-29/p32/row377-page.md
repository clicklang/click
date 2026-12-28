# For your decision: row 377, locals a loop leaves freed

**What it closes.** When a loop pass ends with a local pointing into a block it
freed, Click forgets that the block was freed. It then accepts using the local in
the next pass or after the loop, and can prove results that compilers don't give.

**Why it needs your yes.** It adds about 1,000 net source lines, 811 of them in one new file.
- About 640 are the rule itself.
- About 60 cover loops left from the end of a pass, such as `do ... while`, when a call freed the local's block.
- About 300 keep correct loops that the first version lost: those that use a local whose address is taken, or
  free it in a call or an inner loop.

**Cost:** under 0.2% more work in most loops tried. The most was 2.4%, for 32
pointers set in the innermost of three nested loops.

**What it costs in everyday code.** The usual loops still verify. I checked these, each using `d` before the free:

```c
while (i < 3) { d = get(); free(d); i++; }
while (i < 3) { d = malloc(4); if (d == 0) continue; free(d); }
while (i < 3) { make(&d); free(d); i++; }        // or a call that frees d
```

**Correct loops lost.** In each, a pass leaves a pointer freed and no later pass really uses it.

| Loop body | Way round without changing the C |
|---|---|
| `old = d; d = get(); free(d);` copies the freed pointer and never uses the copy. C calls even that copy doubtful. | none found |
| `*slot = get(); free(*slot);` where `slot` is `&d`. Setting it through `slot` and freeing `d` by name verifies. | none found |
| `if (have) { use(d); } d = get(); free(d); have = 0;` the use never runs | none found: `invariant have == 0;` doesn't help |
| `if (w != 0) { use(w); }` where `w` is always null | `invariant w == 0;` made 8 of 11 such loops verify |
| A later loop resets the pointer, or only the last pass frees or resets it | none found |

In 500 random loops built around locals whose address is taken, 10 of the 356 correct ones are
lost, and none of the 144 false ones is accepted (91 are today). An earlier version lost 70, and 28 of
those freed nothing.
One more shape is lost: a pass fills a local through its address and frees it, `*h = get(); free(*h);` with `h = &x`.
The next pass overwrites `x` before reading it, but only a write to `x` by name counts as that.
`x = get(); free(*h);` verifies. In another worker's set, 12 of 80 correct programs that use an address-taken local
are lost, all of this shape.

A second worker counted the correct programs that Click accepts today and this change refuses:

| Programs | Lost | Lost in an earlier version | False accepted: today | With this change |
|---|---|---|---|---|
| Random loops, 2,729 correct | 135 (4.9%) | 240 | 695 of 1,088 | 0 |
| Loops with calls that free, 1,420 correct | 80 (5.6%) | 215 | 583 of 896 | 0 |
| Loops that free nothing, 1,494 correct | 0 | 26 | none | none |

These counts are from 762f8f2cfd. Programs that only copy a freed pointer were counted apart, on an earlier
version: 80 of 124 and 58 of 90 were lost.

A third worker tried loops in C++ and Rust: of 406 false C++ programs, 212 are accepted today and none with this
change, and none of 416 + 26 correct programs is lost. cJSON (33 of 33) and json-c (16 of 16) still verify.

An earlier version of this page listed too little here: it missed loops that free
the block in a call, such as `make(&d); drop(d);`. Those now verify.

**Still accepted after it, though false:**
- A block that both arms of an `if` free through `&d`, with the arms joined by `branch`:
  `if (c) { drop_at(&d); } else { drop_at(&d); }`. The join forgets that `d` was freed. This happens in a
  loop's body too, so three false loops of this shape still verify with 377 alone, as they do today.
  Row 412 is this hole, and its fix comes right after this one.
- `z = p` inside the loop, then `free(p)` after it.
- A struct field, `y.p`, or a global that a pass leaves freed.
- A local that a call inside the loop leaves freed, when the call's contract
  doesn't say so.
- A pointer to a list's first node, used after a call or loop freed the list
  (row 380).
