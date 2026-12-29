# A folded resource held without a break keeps its cells' values (row 513, design by session 23; nothing built)

**What is wrong.** While a resource is folded, Click doesn't use that an unrelated store or call missed its cells. A pointer
read from a cell before the store no longer matches the cell after it, so (1) freeing the block later isn't noticed for the old
copy, and (2) correct programs that compare the two are refused.

**Rule.** When a resource is opened that the caller has held folded, without a break, since point P, each cell its body owns has
the value it had at P. Only the caller owns those cells, and writing one needs the resource opened first.

**An unbroken hold** is #7710's instance number, with P stored beside it.
- New number, P = here: function entry; a call, lock or join that returns the resource; every fold.
- Stays: a store, call, lock, thread or loop that doesn't take it; a lent view; arms that meet when neither opened it.
- Ends: a call or loop that owns or consumes it.

**Covered:** cells the body owns outright; nested plain resources when opened. **Not covered:** cells only viewed, counted holds,
iterated clauses, abstract resources, mutexes, atomics; array ranges in the first version. Volatile as in the open today.

**Cost:** one lookup and one equality per cell clause at opening, nothing at stores. No values copied. Fact-stable.
Surface form `b->p == at(P, b->p)` (check that every loop head and meeting point has a name `at` accepts).

**Closes** 513 and the 8 lost correct programs of 948. **Doesn't close** 444, 457, 485's losses, or a hand-over before the free.
Expected to lose no correct program (not measured). 150 to 250 kernel lines on top of #7710, about 10 mdtests, 2 scaling tests.
