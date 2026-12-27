# For your decision: row 377, locals a loop leaves freed

**What it closes.** When a loop pass ends with a local pointing into a block it
freed, Click forgets that the block was freed. It then accepts using the local in
the next pass or after the loop, and can prove results that compilers don't give.

**Why it needs your yes.** It adds 652 source lines, 455 of them in one new file.

**Cost:** under 0.2% more work in most loops tried. The most was 2.4%, for 32
pointers set in the innermost of three nested loops.

**Correct programs lost.** Each has a pointer that a pass leaves freed and the next
pass never really uses. Setting it to 0 after the free keeps the program valid.
- The local's address is taken, and the pass frees the block through a different
  pointer: `*slot = m; ... free(m);`. Freeing through the local itself,
  `free(d)`, is fine.
- The next pass reads the local only under a flag, or in a branch that never
  runs, or only the last pass frees it.
- A later loop resets the pointer. Click allows for that loop running no pass.
- The next pass only copies the freed pointer.

In random loop programs that are correct and accepted today, 240 of 2,729 (9%) are
lost. These programs free pointers far more often than real code does. In 189 of the
240, a local's address is taken. All 33 cJSON proofs and all 16 json-c proofs still
pass.

**Still accepted after it, though false:**
- `z = p` inside the loop, then `free(p)` after it.
- A struct field, `y.p`, or a global that a pass leaves freed.
- A local that a call inside the loop leaves freed, when the call's contract
  doesn't say so.
- A pointer to a list's first node, used after a call or loop freed the list
  (row 380).
