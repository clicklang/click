# Decision page for #7710 (DRAFT)

**The question.** Should #7710 land in its current form? Its content has changed since the first yes: it now also handles freed blocks, is less strict about loops, and is merged with the concurrency contracts and nested resource arguments.

**Commit:** ___ on master ___.

## What it closes
A resource can hide a pointer from its reader (`let q: int32* where ...`). Click names that pointer by the resource's arguments, so it takes two resources with equal arguments, or one resource before and after a refold, to hide the same pointer. Master verifies this:
```
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
int32 f() { consumes r(0); consumes r(0); ensures result == 0; } by {
    let { q: a } = unfold(r(0));
    let { q: c } = unfold(r(0));
    have a == c by close();      // false: they own separate cells
    step(); close();
}
```
It also proves wrong results: in one of the PR's tests master proves `g` returns 5, and the compiled program returns 7.

**Row 385 has the same cause.** Unfold `R(h)` and call its pointer `a`, store another pointer in `h->d`, fold, and unfold again as `b`: master proves `a == b`.

**It reaches the newest features.** On master 072c195e39 I found five more false programs with this cause. #7710's merged code refused all five:
- a pointer kept across a call that may replace it, hidden two generic resources deep;
- a use after free of a block hidden the same way (two forms);
- lock, read the protected pointer, unlock, lock again, and claim the pointer is unchanged;
- the same claim after a mutex made from a named storage segment is destroyed.

## Why this one and not the smaller prototype
Of the PR's first 25 false-claim tests that master accepts, #7710 refuses all 25. Lane 7's prototype refuses 8, and newly accepts two false tests that master refuses. Lane 7 also recommends #7710.

## Gains and losses
| All my program sets | Master ___ | #7710 ___ |
|---|---|---|
| Correct programs accepted, of ___ | ___ | ___ (___ gained, ___ lost) |
| Files marked false and accepted, of ___ | ___ | ___ |

**The losses, and the way round each**
1. **A loop that opens such a resource, or lends it to a call, must own it.** With `owns r(0);` on the function, `while (n > 0) { lend(0); n = n - 1; }` is refused until the loop also says `owns r(0);`. `lend` may hand `r(0)` back around another pointer.
2. **A pointer saved before a loop and compared after it.**
   - If the loop only writes ordinary memory, such as `*out`, write `owns *out;` on the loop. The resource is then left alone and its pointer is kept.
   - If the loop owns the resource, carry the pointer in an invariant such as `h->d == old(h->d)`.
   - If neither memory outside the resource nor a field records the pointer, it can't be carried over a loop that owns the resource. Unfold the resource before the loop and fold it afterwards.
3. **Two levels of folding at an exit.** `close()` no longer does this by itself. Write `fold(w(0));` first.

The PR text lists the rarer ones.

- A proof helper (`tactic`) that takes a resource and gives it back renews its hidden pointer, like a call. Way round:
  compare the pointers before using the helper. (Added 13:50, from lane 14; its own page copy has it too, by its word.)

## Limits it does not remove
- **A freed block and an integer address.** If a pointer is tied to a directly owned freed block only by an equal integer address, using it is still accepted, as on master. Equal addresses don't make equal pointers: one past the end of a block can have the address of the next one.
- **Row 392** (a contract that views a cell it also owns) is lane 7's separate fix.

## Size and edits
- Source +___/-___, Rust tests +___/-___, mdtests and examples +___/-___, docs +___.
- Two checked-in proofs, `examples/marked-linked-list` and `c_decreases_resource_witness_child.md`, lose four lines each: facts that can no longer name such a resource.
- One kernel test now states the opposite of before: a returned word equal to a pointer's address no longer proves the hidden pointer is that one.
- Three raise-lower unit tests check the same naming on other facts, and one scaling comparison is slightly looser.

## Checks on ___
Gate ___. C++ import suite ___. Integrations ___. Raise-lower audit ___. Fact-stability audit ___. Attacks by lanes 1, 7, 20 and 26: ___. Not run: nightly, and the full Rust import suite.

## A second, separate question: the loop message
Today it says the loop "may write memory the function gained after it was entered; declare what the loop writes with an `owns` clause". That is misleading when the cause is a hidden pointer. Proposed, not built: "the loop body may write memory outside the write set the loop inherits from the function's contract, such as memory the function gained after it was entered or memory a resource holds through a pointer it hides; declare what the loop writes with an `owns` clause on the loop".

---

**One dependency to check when 391 lands:** if its map of blocks named from one argument keeps only four per class, a fifth could be dropped. I've asked lane 23 whether the use is still refused then.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8

## Recount (12-28, dfdb564544 against master a430638ab4, 1,500 random programs)

| | Master | #7710 |
|---|---|---|
| False programs accepted, of 750 | 364 | 0 |
| Correct programs accepted, of 750 | 607 | 579 |

70 correct programs are lost and 42 gained (sorted by script, not checked by hand).

| Why the correct program is refused | Programs | Way round |
|---|---|---|
| Arms of an `if` that open or fold a box meet before the comparison | 19 | Keep the box open across the `if` |
| A loop lists the box, though it never replaces it | 19 | Keep the box open across the loop; or list only the memory the loop changes |
| A call really replaced the other box being compared | 18 | Keep the first box open across the call |
| A call took only another box | 14 | Keep this box open across the call |

Size: source +2,069/-307 in 33 files; mdtests and examples +4,460/-8. These replace the older counts above.
