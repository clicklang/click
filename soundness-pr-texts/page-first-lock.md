# Decision: make Click forget protected memory when a thread takes a lock

**Should this fix go in?** I recommend yes. It closes a hole that let `click verify` accept false claims about code that uses mutexes or atomics. In our tests it cost no correct program.

## The hole

A function that borrows a mutex can say in its contract what the protected value was when it was called. Click went on believing that value after the function took the lock, although another thread can change it in between. So this verified:

```click
uint32 peek(struct counter* c) {
    owns access: mutex_use(&c->mu, cs(c));
    ensures result == old(c->value);
}
```

A complete program built on this verified as returning 1 and really returned 0, with no second thread involved. The same mistake existed in three other places:

- a call to a function that takes the lock
- a loop that calls one
- an atomic load that receives data from another thread

With the fix, Click forgets the value in all four.

## What it costs

**Correct programs lost: none found.** All 11,343 gate tests pass, including the mutex and atomics tests, and no checked-in proof changed. In a separate set of 124 everyday lock functions, every one that verified before still does. The nightly tests haven't run.

**One proof lost.** A test function returns 0 or 1 depending on the protected value, and claims only that the result is 0 or 1. The claim is true with any number of threads. Its proof used the value from function entry to skip one of the two cases, which is the hole itself. An honest proof exists and verifies: handle both cases after taking the lock.

**Time.** The first lock in a function now does some work for each memory cell the thread already owns, once. Later locks don't repeat it:

| Other cells the thread owns | First lock (work units) | Each later lock |
|---|---|---|
| 16 | 159 | 63 |
| 64 | 543 | 63 |
| 256 | 1,983 | 63 |

In single timed runs with up to 128 other mutexes or cells, I saw no clear slowdown.

## Why it needs your decision

- **It edits an existing test**, `one_acquire_and_settle_ignore_unrelated_flags_and_resources`, which checks that an atomic load doesn't get slower as unrelated memory grows.
  - **Before:** it measured a thread's very first load.
  - **After:** it does one load first, then measures the next. The pass condition is the same, and a new one limits the first load to a fixed cost per cell.
- **It is larger than a small fix:** 202 source lines added and 94 removed, not counting tests.

Commit `c420699565`, branch `claude/soundness-14-first-lock-forgets`.
