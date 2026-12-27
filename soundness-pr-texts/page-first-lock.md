# Decision: make Click forget protected memory when a thread takes a lock

**Should this fix go in?** I recommend yes. It closes a hole that let `click verify` accept false claims about code that uses mutexes or atomics. In our tests, one true claim needs its proof rewritten, and nothing else was lost.

## The hole

A function that borrows a mutex can say in its contract what the protected value was when it was called. Click went on believing that value after the function took the lock, although another thread can change it in between. So this verified:

    uint32 peek(struct counter* c) {
        owns access: mutex_use(&c->mu, cs(c));
        ensures result == old(c->value);
    }

A complete program built on this verified as returning 1 and really returned 0, with no second thread involved. The same mistake existed in three other places:

- a call to a function that takes the lock
- a loop that calls one
- an atomic load that receives data from another thread

With the fix, Click forgets the value in all four.

**A second version closed a gap in the first.** A mutex can protect different memory depending on a value it also protects, such as a tag that says which of two fields is in use. The first version trusted the tag as it was before the lock. Now, if what the mutex protects depends on anything read from memory, Click forgets everything the thread doesn't own.

## What it costs

**Correct programs lost: none found.** All 11,364 gate tests pass, including the mutex and atomics tests, and no checked-in proof changed. In a separate set of 124 everyday lock functions, every one that verified before still does. The full nightly tests haven't run. One nightly audit did run, and its single failure is also there without this fix.

**One proof lost.** A test function returns 0 or 1 depending on the protected value, and claims only that the result is 0 or 1. The claim is true with any number of threads. Its proof used the value from function entry to skip one of the two cases, which is the hole itself. An honest proof exists and verifies: handle both cases after taking the lock.

**Time.** The first lock in a function now does some work for each memory cell the thread already owns, once. Later locks don't repeat it:

| Other cells the thread owns | First lock (work units) | Each later lock |
|---|---|---|
| 16 | 175 | 79 |
| 64 | 559 | 79 |
| 256 | 1,999 | 79 |

With up to 128 other mutexes or cells beside it, a test function verified in the same time as before, within noise.

## Why it needs your decision

- **It edits an existing test**, `one_acquire_and_settle_ignore_unrelated_flags_and_resources`, which checks that an atomic load doesn't get slower as unrelated memory grows.
  - **Before:** it measured a thread's very first load.
  - **After:** it does one load first, then measures the next. The pass condition is the same, and a new one limits the first load to a fixed cost per cell.
- **It is larger than a small fix:** 252 source lines added and 102 removed, not counting tests.

Commit `41bc1f1838`, branch `claude/soundness-14-first-lock-forgets`.
