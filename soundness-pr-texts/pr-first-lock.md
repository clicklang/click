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

**What stops verifying:** claims and proofs that carry a value of protected or published memory from function entry past a lock, an acquire load, or a call or loop that may do either. A proof may have used such a value without its claim being false. It then has to use the value read under the lock. No checked-in proof changed.

A function that never locks can still promise `c->value == old(c->value)`. Its callers can't use that for a value they read later, because their own lock forgets it.

**Tests:** four small programs that must be refused (lock, call, loop, acquire load), one that must verify, and a scaling test for the lock.

This also edits an existing test, `one_acquire_and_settle_ignore_unrelated_flags_and_resources`. A thread's first acquire load now files each cell written so far under its owner, once, in an index that calls already use. The test does that first load before it measures. Its assertion is unchanged, and a new one limits the first load to a fixed cost per cell.

Not run: nightly tests and `scripts/audit.sh fact-stability` (no lowering code changed).

```text
Design check
- Part: fast (runtime steps for locks and atomics; the owned-footprint derivation behind calls and loops)
- Why this part: this decides which memory survives a step, and it needs no search
- Fast: the payload's footprint comes from the one selected right and its definition. Kept cells come from the store's existing ownership index, which follows changes. Scaling test `typed_acquisition_forgets_its_payload_without_visiting_other_owned_cells`, 16/64/256 unrelated owned cells: the first lock files each cell once (159/543/1983 units), a later lock costs 63 at every size
- Slow: no change
- Fact-stable: no lowering change
- Failure: the claim stays unproved, and a payload whose resource isn't defined is refused at the acquire load
```

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
