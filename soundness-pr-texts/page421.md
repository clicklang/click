# Row 421 (with 433 and 434): freeing a block through a resource with a named value

`d0775df614` on `claude/soundness-26-differential-fuzz`, to merge after rows 380 and 381. All 11,432 of the repo's regular tests pass. Three nightly tests were run by name and pass; the rest were not run here.

**The hole (421).** You can give a resource a named value (a `field`). When a call took a block through such a resource, Click treated the call as freeing nothing. The caller could go on using the old pointer, and Click would prove wrong results about it. Without a field, the same program was refused correctly.

**Also fixed (433, 434).** Click refused some correct programs that free a block next to a list. Those now verify.

**What it adds once 380 and 381 are in.** These are 3,000 random programs that pass blocks around:

| Programs accepted with 380 and 381 | Now refused |
|---|---|
| False | 505 of 526 |
| Correct | **63 of 792** |

3,000 random programs on lists and 377 everyday ones (C, loops, C++) give the same answers with and without it.

**The 63 lost programs.** All use a resource with a field. For 39 of them, master refuses the same program without the field too; they passed only because of the hole. The other 24 are real losses, all one pattern: a call that looks at a memory cell while taking a block. Click can't tell that the two are separate.

**Ways round.** For that pattern, extra proof lines before the call, or a separation stated in the contract. For the 39, I found none in the few I tried.

**Still accepted wrongly**
- 21 false programs are left in that set:
  - 17 replace a block inside a loop (row 430, lane 23).
  - 3 keep a freed pointer in a memory cell, and a later loop makes Click forget it was freed.
  - 1 is a separate hole that lane 29 has.
- A call that may replace a block inside something the caller keeps, when its contract doesn't say so. That is row 437, with lane 12.

**The decision.** Take the fix with these losses, or wait for a follow-up that recovers the 24. Recommendation: take it, because the false programs it stops far outnumber the correct ones it costs.
