# Keep the cost of a call at an unknown offset independent of the buffer size

`memset(p + i, 0, 2)` with an unknown `i` could run out of the step budget once the caller knew the values of a few dozen bytes. Correct programs were refused, and a slightly larger buffer or one more call was enough to cause it.

**Cause.** At a call that writes at an unknown offset, each known byte was asked about separately: can the call write this one? For a byte that no stated fact separates from the write, each question is a proof search that fails, at about 5,000 to 8,000 work units per byte. Whether the caller still owned the byte, a single lookup, was asked last.

**Change**
- A call first looks up whether the caller still owns the memory. The search for a separation runs only if it does not.
- For a run of known cells the question is asked once about the whole run. If that fails, halving from both ends finds the part the write may reach.
- If more than 8 cells remain in reach, their known values are dropped together. With 8 or fewer, each is asked as before.

No limit is raised and no existing test is changed.

| Work for the call `memset(p + (i + 4), 0, 2)` beside a viewed `q` | before | after |
|---|---|---|
| 16 bytes in each buffer | 299,000 | 87,000 |
| 64 | 1,065,000 | 92,000 |
| 1,024 | refused, out of budget | 101,000 |
| 16,384 | refused, out of budget | 109,000 |

**Why dropping values together is safe.** Dropping a known value only makes Click know less. It can make a correct program harder to prove, never a false one provable. A program could only notice the limit if it has more than 8 known cells in reach, has a fact that excludes one in the middle, and uses that cell's value afterwards. I wrote 24 such programs with 6 to 20 cells in reach, 16 of them over the limit. All verify before and after, because a later read can still use the separation fact. For example, with 20 known cells in reach:

```c
void g(unsigned char *p);
int f(unsigned char *a, int i) { a[0] = 1; /* ... */ a[19] = 20; g(a + i); return a[10]; }
```
```click
extern void g(uint8* p) { owns p[0..1]; }
int32 f(uint8* a, int32 i) {
    owns a[0..20];
    requires 0 <= i and i < 20;
    requires separate(memory(a[10..11]), memory(a[i..i+1]));
    ensures result == 11;
}
```

**Still linear.** Separate single cells the caller only views, such as struct fields, still cost about 8,000 units each. Keeping them would change what `a_call_rechecks_cached_members_after_ownership_withdrawal_or_width_change` expects, so this change leaves them alone.

```text
Design check
- Part: call effects on cached cells (fast)
- Why this part: every call step applies it, and expansion cannot remove the cost
- Fast: ownership by one index lookup keyed by the access; a run by one question plus a logarithm of its length; scaling tests at 64 to 4,096 and 64 to 16,384 bytes
- Slow: not touched
- Fact-stable: facts only decide which cached values are kept, never the term a read produces; audit has 0 failing
- Failure: unchanged; a read of a dropped cell says the call may have written it
```

## Testing

`scripts/check.sh` passes and Clippy is clean. The fact-stability audit has 0 failing. Over 26,657 programs, no false one became accepted and no correct one was lost. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
