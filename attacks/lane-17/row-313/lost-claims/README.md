# The true claims lost on code that swaps and grows buffers

Lane 20 generated programs that swap, grow and move buffers far more often than
ordinary code. Of 82 true claims that master verifies, the series refuses 19 with
the optional last commit and 20 without it. Every one has a repair in
`repaired/`, which verifies with and without that commit. The same block of
`have` steps repairs three of the five causes.

| Cause | Of the 82 | Short program | Does the last commit save it? | Way round |
| --- | --- | --- | --- | --- |
| Two buffers trade places, and the claim is about a cell separate from both | 14 | `causes/swap0.click` | no | `causes/swap1.click`: prove the claim from the parts, right after the scope |
| The resource grew | 3 | `causes/grow0.click` | no | `causes/grow1.click`: the same block |
| The buffer pointer moved to another range of the same length | 1 | `causes/move0.click` | no | `causes/move1.click`: the same block |
| Opened and written in only one arm of a `branch` | 1 | `causes/arm0.click` | no | `causes/arm1.click`: `branch ensuring` with the claim, and a `have` of it in both arms |
| A `contains` claim about a resource opened and closed again | 1 | `causes/refold0.click` | yes | `causes/refold1.click`: `contains_trans` through the resource at `function.entry` |

In each pair the program ending in `0` is what master accepts and the series
refuses, and the one ending in `1` verifies with the series.

In the first three causes the resource covers other cells than before, so the
old claim says nothing about it. Master accepted the old claim anyway, which is
the same reasoning that accepts the false ones. In the last two
the resource still covers those cells. The one-arm claim is refused only because
each arm dates it from a different point.

Programs by cause:

- Trade places: T_1_3, T_1_13, T_1_15, T_2_1, T_2_25, T_2_43, T_3_0, T_3_3,
  T_3_10, T_3_11, T_3_37, T_3_55, T_4_17, T_4_28.
- Grew: T_1_24, T_3_17, T_4_9.
- Pointer moved: T_4_2.
- One arm: T_3_31.
- Opened and closed again: T_4_1.
- Two more found after the 82 were counted: T_4_31 (grew) and T_4_49 (traded
  places twice).

Some repairs say more than the short program does:

- The block goes right after the scope that changed the resource, not at the end
  of the function. After a later scope the parts are no longer those of the
  resource it folded.
- When the new range is known only by its values, state them first:
  `have q->d == &a[1]`, `have q->n == 1`, and the separation of that range.
  Without them the block can run out of work.
- T_1_24 and T_3_17 open the resource again after it grew. They name the state
  between the two scopes, for example `at(statement(0).exit, buf(p))`, and
  apply `contains_trans`.

The losses that lane 19 found beside an unrelated resource are a different
defect, now fixed. It explains none of these.

`causes/gen.py` writes the ten short programs. The 82 come from lane 20's
`l1.py`, seeds 1 to 4.
