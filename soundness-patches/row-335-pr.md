Goes on top of lane 5's change (443d0b9f7a), which records what a call leaves written or unwritten.

## False claim

`owns uninitialized(r)` promises the caller that what it wrote in `r` survives the call. `click verify` accepted a function that breaks the promise:

```c
void take(unsigned char *a);
void un(unsigned char *q) { take(q); }
int top(unsigned char *p) { p[1] = 5; un(p); return p[1]; }
```
```click
extern void take(uint8* a) { consumes uninitialized(a[0..4]); produces uninitialized((a + 0)[0..4]); }
void un(uint8* q) { owns uninitialized(q[0..4]); }
int32 top(uint8* p) { owns p[0..4]; ensures 0 == 0; }
```

`take` may return the bytes unwritten, so `top` can read bytes nobody wrote.

## Cause

`un` was checked for holding `q[0..4]` at its return, not for whether a call it made had handed bytes of it back unwritten.

## Fix

1. A call that hands bytes back unwritten records them. The record is joined over branches and loop exits.
2. A function that borrows memory as `uninitialized` must have written those bytes again at its return, and at the end of each loop pass. A function used for a named contract is held to the same.
3. `consumes uninitialized(r); produces uninitialized(r);` is accepted. It used to be refused as another spelling of `owns uninitialized(r)`, but it means something else: the bytes may come back unwritten. The new error message names it.

Handing back one byte unwritten also no longer shortens a longer unwritten range recorded at the same address.

## Changed contract in an existing test

`mdtests/a_read_beside_a_buffer_filled_in_pieces.md`, `f`: `owns uninitialized(a[1..5])` becomes `consumes uninitialized(a[1..5]); produces a[1..2]; produces uninitialized(a[2..5]);`. The old contract claimed too much: `f` gives `a[2..5]` to a call that may return it unwritten. The old form is kept as a test that must fail, `a_buffer_handed_back_in_pieces_is_not_returned_as_kept.md`.

## Correct programs newly refused

Each loses borrowed bytes to a call and does write them again:

| Program | What to do |
|---|---|
| `memset` of constant length over the lost bytes | `instantiate` its `defined` promise, once per byte |
| `memset(a, 0, n)` with variable `n` | no full repair |
| lost in each loop pass, written after the loop | consume and produce them |
| lost before a loop, written inside it | no repair |
| a padded struct lost whole in a loop and written field by field | `produces *p` |
| lost at `p + i`, written at `p[1]`, with `i == 1` | no repair found |
| lost length known only from facts, or a write known only from `defined`, at a loop exit | no repair found |

A function that need not promise the bytes back can use the pair in point 3.

## Checks
On 443d0b9f7a:
- `scripts/check.sh` passes on this change (11,044 unit tests, mdtests, examples), and with lane 4's rows 347 and 353 patch and lane 25's stack repair on top (11,045). The Charon suite was skipped.
- The fact-stability and raise-lower audits show the same failures as the base. They ran before point 3 was added.
- Three attack sets, written by other sessions against point 1 and 2, found no false program accepted.
- 4,368 wider programs: no correct one lost, no new false one accepted. They ran before the last repairs and point 3.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43KQjZ8S7h38ySBg1xz
