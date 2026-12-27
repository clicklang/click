# Keep freed pointers freed where branches join

```text
Design check
- Part: symbolic execution of calls and frees, and the join of two arms (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: a step that ends a block visits the pointers the facts equate with it, keyed by the block's address;
  a join visits the equalities, comparisons and marks its arms added since the split, by a diff of shared maps, and
  records its arms under its program point; of the cells it visits those an arm changed. A use of a pointer read from a cell looks up the join
  that its read is named after, only if the cell held a stale pointer on some path, and asks each earlier join about
  that cell once. Cells that did hold one cost a visit per join. Scaling tests `marking_a_freed_blocks_pointers_visits_only_those_equal_to_it` (16, 64 and 256
  unrelated equalities and freed blocks; 8, 32 and 128 related ones) and
  `marking_what_an_arm_learned_visits_only_its_own_equalities` (16, 64, 256),
  `marking_what_an_arm_compared_visits_only_its_own_comparisons` (16, 64, 256) and
  `asking_what_joined_arms_left_in_a_cell_visits_each_join_once` and
  `reading_many_cells_after_many_joins_asks_no_join_about_a_cell_never_stale` (8, 32 and 128 joins in a row)
- Slow: none
- Fact-stable: adds no fact and changes no term; it only selects a refusal
- Failure: `use of a pointer into a freed allocation`, or `use of a pointer to a local whose lifetime has ended`
```

## Problem

`if (c) { drop_at(&d); } else { drop_at(&d); } u = d == 0;` verified when the proof rejoined the arms. The
contract of `drop_at` says `*x == old(*x)`, which is how Click knows that `d` is freed. The join keeps neither
arm's facts, so `d` was usable again. `switch` had the same hole, and so had a pointer in a memory cell.

## Change

- A step that ends a block marks each pointer that the facts equate with one into it, directly or in a chain. A
  mark is keyed by the pointer's block, as row 377's marks for loops are.
- At a join, a pointer that an arm learned to equal a freed one is marked too: a contract can state the equality
  under a condition that only the arm decides, and `if (p == d)` states it with a comparison. The caller's
  pointers share one block, so one of them is marked by its offset.
- The joined state keeps the marks of both arms, also when the arms end in equal states.
- A join of different states remembers its arms if a pointer may be stale by then. A pointer read from a cell the
  join may have changed is refused if either arm left a stale one there. That covers a cell that was stale before
  the branch and that one arm overwrites, itself or through a call.
- A mark says whether the pointer was freed or its local ended, so the refusal names the right cause.

A related-alias visit is linear in the pointers equal to the freed one, each of which gets a mark.

## What is lost

A correct program that uses the pointer after the join under the same condition that kept it usable:
`if (k) { v = same(d); drop_at(&d); } else { v = 0; drop_at(&d); }`, then `if (!k) u = v == 0;`. Proving each
arm to the end instead of joining them still works.

In 600 random joined `if`s, none of 300 false programs is accepted (20 on master, 11 with row 377), and the 276
correct ones that verify on master still do. None of them tests one condition twice.

## Still accepted

`if (k) { v = p; } free(p); u = v == 0;`: the join doesn't record that `v` may be `p`, so the later free doesn't mark
it. A pointer in a memory cell that a loop leaves freed isn't covered either.

`d = keep(&t);` where `t` has ended and only the contract of `keep` says that `d` is `&t`. It needs no join.

## Checked

@@CHECKED@@

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
