# Forget protected memory when a thread receives it

Click accepted false claims about memory that a mutex protects.

A function that only borrows a mutex doesn't own the memory behind it, but its contract can still name that memory as it was at function entry, in `old(c->value)` or a `requires`. Click forgot this value at an unlock, but kept it across the function's first lock. So this verified, although another thread can write the value before the lock is taken:

```click
uint32 peek(struct counter* c) {
    owns access: mutex_use(&c->mu, cs(c));
    ensures result == old(c->value);
}
```

The same happened when a thread received a published payload through an acquire load, and across a call or a loop that may lock and write the value.

**The change**

- Acquiring a mutex through a borrowed `mutex_use` forgets the payload's memory. Cells the thread owns keep their values.
- A subscriber's acquire load does the same for the payload it can receive.
- The write footprint of a typed `mutex_use`, and of a `subscriber` right, now includes the payload. Calls and loops that hold either one therefore forget it too.
- Which memory a payload covers can itself depend on protected memory, such as a tag or a pointer. What the thread believed before the lock no longer decides that. If any part of the payload's extent is read from memory, all memory the thread doesn't own is forgotten.
- The existing flag for "this resource's extent is read from memory" ignored the arguments of named children and the guards of clauses. It now counts both.

**What stops verifying:** claims and proofs that carry a value of protected or published memory from function entry past a lock, an acquire load, or a call or loop that may do either. A proof may have used such a value without its claim being false. It then has to use the value read under the lock. No checked-in proof changed.

A function that never locks can still promise `c->value == old(c->value)`. Its callers can't use that for a value they read later, because their own lock forgets it.

**Tests:** nine small programs that must be refused, two that must verify, a unit test for the flag, and two scaling tests for the lock.

This also edits an existing test, `one_acquire_and_settle_ignore_unrelated_flags_and_resources`. A thread's first acquire load now files each cell written so far under its owner, once, in an index that calls already use. The test does that first load before it measures. Its assertion is unchanged, and a new one limits the first load to a fixed cost per cell.

`scripts/audit.sh fact-stability` reports one failure in about a million checks, in `mdtests/unfolding_a_struct_does_not_write_bytes_inside_an_eight_byte_field.md`. The same failure occurs without this change. The full nightly suite was not run.

```text
Design check
- Part: fast (runtime steps for locks and atomics; the owned-footprint derivation behind calls and loops)
- Why this part: this decides which memory survives a step, and it needs no search
- Fast: the payload's extent comes from the one selected right and its definition, and whether it reads memory is a flag computed once when definitions are installed. Kept cells come from the store's existing ownership index, which follows changes. Scaling tests `typed_acquisition_forgets_its_payload_without_visiting_other_owned_cells` and `typed_acquisition_forgets_unnamed_memory_without_visiting_owned_cells`, 16/64/256 unrelated owned cells: the first lock files each cell once (175/559/1999 and 146/530/1970 units); a later lock costs 79 and 50 at every size
- Slow: no change
- Fact-stable: no lowering change
- Failure: the claim stays unproved
```

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
