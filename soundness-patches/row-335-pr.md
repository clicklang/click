Title: Refuse to hand back borrowed unwritten memory that a call took away

`owns uninitialized(r)` promises the caller that what it wrote in `r` survives the call. `click verify` accepted functions that break this promise. This PR refuses them. It follows #8003, and also closes a false program that #8003 accepts and master before it refused: a buffer of variable length lost after a loop (`lp_n2` in the comparison below).

Design check
- Part: call, loop and return checks in the kernel (fast)
- Why this part: every return of borrowed memory must know whether a call took bytes of it away
- Fast: a return, a loop's end and a loop exit visit only what calls lost since the entry or the loop's head, found by comparing two persistent maps. Each lost range is placed against the returned one by lookups of their own bounds. `returning_a_borrowed_range_visits_only_what_was_dropped` (8 to 512 unwritten ranges, 32 to 128 lost), `a_rewritten_loss_is_asked_about_once_per_value` (32 to 256 values) and `a_lost_prefix_is_told_from_the_rest_whatever_else_is_known` (8 to 512 equalities)
- Slow: none
- Fact-stable: no lowering changes
- Failure: "the function borrows `uninitialized(...)`, and a call it made returned bytes of it unwritten that the function's caller may have written", or "a call in the loop body returned bytes unwritten that the function's caller may have written"

## False claim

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

`take` may hand the bytes back unwritten, so `top` can read a byte nobody wrote. `un` was checked for holding `q[0..4]` at its return, but not for whether a call had handed bytes of it back unwritten.

## Fix

1. A call that hands bytes back unwritten records them: where they start, how many, and the range the call named when its length is not a constant. The record is joined over branches and loop exits.
2. A function that borrows memory as `uninitialized` must have written those bytes again at its return and at the end of each loop pass. A function used for a named contract is held to the same. Bytes no call took may stay unwritten, and a lost `p[0..k]` takes nothing of a borrowed `p[k..n]`.
3. `consumes uninitialized(r); produces uninitialized(r);` is accepted. It used to be refused as another spelling of `owns uninitialized(r)`, but it says something else: the bytes may come back unwritten. The new error message names it.
4. A returned range whose length only the facts bound, such as `produces p[0..n]` with `n <= 2`, is checked per element, not per byte. So `p[0] = 1; p[1] = 1;` on an `int *` now fills it; it was refused before.

Handing back one byte unwritten also no longer shortens a longer unwritten range recorded at the same address.

## Changed contract in an existing test

`mdtests/a_read_beside_a_buffer_filled_in_pieces.md`, `f`: `owns uninitialized(a[1..5])` becomes `consumes uninitialized(a[1..5]); produces a[1..2]; produces uninitialized(a[2..5]);`. The old contract claimed too much: `f` gives `a[2..5]` to a call that may hand it back unwritten. The old form is kept as a test that must fail, `a_buffer_handed_back_in_pieces_is_not_returned_as_kept.md`.

## Compatibility

**Some correct programs are refused.** Each loses borrowed bytes to a call and does write them again, in a way the check does not see:

| Program | Way round |
|---|---|
| `memset` of constant length over the lost bytes | `instantiate` its `defined` promise, once per byte (`memset_writes_borrowed_bytes_a_call_lost.md`) |
| `memcpy` over the lost bytes | none found: its contract promises bytes equal to the source, not that they are defined |
| `memset(a, 0, n)` with variable `n` | none that keeps the contract |
| lost in each loop pass, written after the loop | `consumes uninitialized(r); produces r;` |
| lost before a loop, written inside it | none that keeps the contract |
| a padded struct lost whole in a loop and written field by field | `produces *p` |
| lost at `p + i`, written at `p[1]`, with `i == 1` | none found |
| lost length known only from facts, or a write known only from `defined`, at a loop exit | none found |

A function whose caller does not need the bytes back can always use the pair in point 3. Its caller can then no longer read what it wrote there before.

## Checks

- On this branch (#8003 at 29cdcb2a5e, with master 395ee5a2f9): `scripts/check.sh` passes, 11,198 unit, API and proof tests, Charon's included, and the 5 fixture suites. Clippy reports nothing.
- 9,718 programs written for this and earlier holes, compared with cf74babc7d, the #8003 head before its last merge of master: no false one newly accepted, 214 false ones closed, 21 correct ones refused (the shapes in the table), 24 correct ones newly accepted.
- 263 hand-written programs from another session, on the same two builds: identical verdicts. 3,000 random ones, on an earlier base: identical too.
- The fact-stability and raise-lower audits show the same failures as the base. They ran on an earlier base (8fafa18727) and before the commit that keeps a lost range's variables apart from fresh ones.
- The cJSON and json-c integration proofs pass, run on that same earlier build. None of the refused shapes occurs in our cJSON, json-c or Bitcoin proofs: the only contracts there that hand memory back unwritten are allocators returning a new block.
- C++ functions left by an exception are covered: three false programs that lose the bytes on the normal exit, the throwing one or both are refused, and two correct ones still pass (run by hand; a C test covers the throwing exit).

Size: 535 lines added and 39 removed in `src` without test files, 22 new mdtests and 1 changed, 4 scaling and unit tests, and 15 lines in the language reference.

Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43KQjZ8S7h38ySBg1xz
