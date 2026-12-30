# Draft: correct programs #7710 refuses (from session 14, 04bf200829 plus local fixes; recount in the final round)

Of 727 programs that only master accepts: 490 rightly refused, 205 correct with a way round, 9 correct without, 23 were bugs of the change (fixed).

**The loop shape (156 of the 205).** `int *x = b->p; while (n > 0) { bump(b); n = n - 1; } return x == 0;`
- Enough on master: `loop { decreases n; }`
- Now: `loop { owns bx(b); invariant b->p == x; decreases n; }`. The invariant is needed only if a pointer from before the loop is used after it, and it needs `ensures b->p == old(b->p)` on `bump`.
- If the loop does not touch the box: list what it writes, `loop { owns w[0..1]; decreases n; }`.
- 155 of the 156 verify this way on the branch, and on master too. The last loop writes no memory: unfold the box before it and fold it after.

**The 9 without a way round that keeps the statement.**
- Eight name a resource that hides a pointer inside `contains(...)` or `separate(...)`, as `have contains(r(0), cell(z))` with `resource r(k) { let q ...; owns cell(q); }`. `r(0)` no longer says which block is meant. One is the marked-linked-list example, where the change removes 4 lines the proof did not need.
- One has an `or` in the resource, `let q where b->p == q or b->p == 0`: `x = b->p; op(b); return x == 0;` is refused although `op` ensures `b->p == old(b->p)`.
