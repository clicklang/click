# A record of which held resource a block may be in (#500)

Agreed with session 14. #7710 goes first with its present record; this comes after it and row 489.

Design check
- Part: call and free application (fast)
- Why this part: it decides which blocks a step ended, and every later use reads it
- Fast: `holder -> groups` and `possible name -> group`, both keyed; a use keeps its one lookup by name. Scaling test: blocks hidden 4/16/64, calls passing one pool on 4/16/64, unrelated holders 4/64
- Slow: nothing
- Fact-stable: no term changes; facts only refuse a use
- Failure: `use of a pointer into a freed allocation`, naming the call that gave the holder up

## Record

A call or `free` that leaves blocks undecided makes one group. It lists the possible names of the blocks, each with its own reasons:
- `held by H1, H2, ...`: what the step gave back that may own the block (row 500)
- `ended if C`: the step ends it under an open condition. C is a fact fixed at the call; a read of memory in it keeps its version
- `may have ended`: no condition the caller can write, as for a hidden `q` with `q == x or q == y`. This is what #7710 records for every name today

A name can have a holder and a condition. `c(x, n)` hides q with `n == 1 implies q == x`, and a call gives `c(x, n)` back: when `n == 1` the block is x's and still held, so x is usable. #7710 refuses it.

## What changes a group

- A step gives up holder H and gives back K: K, as one new group, takes H's place in H's groups. An older group points to the new one, so passing a pool on does not copy its blocks.
- The last holder leaves: the blocks count as freed, under C if there is one.
- `unfold(H)` and `fold(H)` replace H by what they produce, in the same way.
- Join: a block freed in one arm counts as freed, as now. Otherwise the holders of both arms are joined.
- Loop: it gives up and gives back the resources it declares, like a call. Groups made inside the body do not cross the back edge; that is a gap to document.

## What a use asks

- Freed, or `may have ended`: refused.
- `held by`, with a holder left and no other reason: accepted, as now. It is undecided, and a known gap.
- `ended if C`: refused unless the facts decide C false. One exact or equality-class question, and no search.

## Holders

One definition for both calls, the one the first call uses today: an allocation that may be the same block, a fold whose body names a hidden one, or a list that could own the block at its own parameter. An abstract resource or a mutex right does not count. Row 505 shows why: a call that puts the block behind a mutex and a call that frees it can have the same contract, so both must be refused. A correct program compares the pointer before the call.

A holder is named by the identity #7710 gives each held instance (`HeldInstance`), which no renaming of variables changes. An allocation is named by its address, renamed with the state. Several units held as one count have no identity: they are named by their fact, and leave only when none is held.

## Cost

Each link from a group to a holder is made once and removed once. A step pays for the holders it gives up and gives back, never for all undecided blocks or all resources held.

## What the experiment lost

The experiment has `held by` only, no conditions, and finds holders by scanning.
- 1,176 repository mdtests and session 7's 555 and 1,476 programs: 0 changed. How often they reach the rule was not counted.
- Own programs: 1 correct one lost (a block that goes from a hidden cell to behind a mutex). Free lists and pools that return, swap or free a node keep their verdict.
- 13 programs newly refused. In 2 of them the block may have moved into an abstract resource, so the contract allows both readings.

## Size

About 300 to 400 lines plus tests. This is a guess: the experiment was 129 lines. It could land in two parts, `held by` first and `ended if C` second.

