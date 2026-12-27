# For your decision: row 377, locals a loop leaves freed

**What it closes.** When a loop pass ends with a local pointing into a block it
freed, Click forgets that the block was freed. It then accepts using the local in
the next pass or after the loop, and can prove results that compilers don't give.

**Why it needs your yes.** It adds 509 source lines, 327 of them in one new file.

**Cost:** under 0.1% more work in loops with 2, 4 and 8 such locals.

**Correct programs lost.** Each has a pointer that a pass leaves freed and the next
pass never really uses. Setting it to 0 after the free keeps the program valid.
- The local's address is taken, and the pass frees the block through a different
  pointer: `*slot = m; ... free(m);`. Freeing through the local itself,
  `free(d)`, is fine.
- The next pass reads the local only under a flag that makes the read harmless.
- The next pass only copies the freed pointer.

**Still accepted after it, though false:**
- `z = p` inside the loop, then `free(p)` after it.
- A struct field, `y.p`, that a pass leaves freed.
- A local that a call inside the loop leaves freed, when the call's contract
  doesn't say so.
- A pointer to a list's first node, used after a call or loop freed the list
  (row 380).
