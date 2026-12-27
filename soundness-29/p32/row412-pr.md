# Keep freed pointers freed where branches join

```text
Design check
- Part: symbolic execution of calls and frees, and the join of two arms (fast)
- Why this part: every evaluated pointer use must be checked for undefined behavior
- Fast: a step that ends a block visits the pointers the facts equate with it, keyed by the block's address;
  a join visits the equalities, marks and written cells its arms added since the split, by a diff of shared
  maps. Scaling tests `marking_a_freed_blocks_pointers_visits_only_those_equal_to_it` (16, 64 and 256
  unrelated equalities and freed blocks; 8, 32 and 128 related ones) and
  `marking_what_an_arm_learned_visits_only_its_own_equalities` (16, 64, 256)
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
- At a join, a pointer that an arm learned to equal a freed one after the free is marked too. A contract can
  state the equality under a condition that only the arm decides.
- The joined state keeps the marks of both arms, also when the arms end in equal states. A memory cell that an
  arm left holding a freed pointer, or the address of an ended local, is marked in the joined state.
- A mark says whether the pointer was freed or its local ended, so the refusal names the right cause.

A related-alias visit is linear in the pointers equal to the freed one, each of which gets a mark.

## What is lost

A correct program that uses the pointer after the join under the same condition that kept it usable:
`if (k) { v = same(d); drop_at(&d); } else { v = 0; drop_at(&d); }`, then `if (!k) u = v == 0;`. Proving each
arm to the end instead of joining them still works.

In 600 random joined `if`s, none of 300 false programs is accepted (20 on master, 11 with row 377), and the 276
correct ones that verify on master still do. None of them tests one condition twice.

## Still accepted

`d = keep(&t);` where `t` has ended and only the contract of `keep` says that `d` is `&t`. It needs no join.

## Checked

@@CHECKED@@

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43J2aGp7zMFe3HsHUiv
