# Check all of a copy that reaches past what a call lost

Fixes a false acceptance that #8017 introduced.

When a call hands borrowed bytes back unwritten, a later `memcpy` of written bytes can fill them again. #8017 recorded that refill and stopped there. If the copy was longer than the lost bytes, nothing checked the rest of it, so bytes copied from unwritten storage still counted as written:

```c
void take(unsigned char *a);   /* takes a[0], hands it back unwritten */
int f(unsigned char *a) {      /* a[0..4] is the caller's memory */
    unsigned char x[4];
    x[0] = 4;
    a[0] = 1; a[1] = 1; a[2] = 1; a[3] = 1;
    take(a);
    memcpy(a, x, 2);
    return a[1];               /* x[1] was never written */
}
```

This was accepted. Now the rest of the copy is checked like any other copy, and the refill counts only if that check finds nothing wrong. `memmove`, heap and local destinations and struct copies made with `memcpy` had the same gap and are fixed too.

```text
Design check
- Part: call effects on initialization (fast)
- Why this part: it decides what a copy leaves written, on every copy step
- Fast: no new read or index; the checks that already ran for other copies now also run for this one. Existing
  scaling test a_copy_over_lost_bytes_visits_only_its_own_source still passes
- Slow: none
- Fact-stable: lowering is not touched
- Failure: "representation copy with a possibly uninitialized source needs an exact raw output or a known span in
  automatic or heap storage"
```

## Correct programs this refuses

A correct program is newly refused when all three hold:
- its copy starts at bytes a call lost and runs past them;
- the source is unwritten somewhere in that further part;
- the program overwrites those bytes before reading them.

Click already refuses a partly written copy into a caller's memory when no bytes were lost. These programs passed only because the earlier loss skipped that check. To get one accepted, copy only the written bytes, or write the whole source first.

- 1,000 random programs aimed at this shape: 78 wrong ones are newly refused, and so are 43 correct ones. All 43 were also refused before #8017, 39 of them for this reason and 4 at an earlier call Click couldn't check then.
- 1,200 general random programs: no verdict changes.
- 11 more correct programs found by review are newly refused. 9 of them are the same case: with `memcpy`, they were also refused before #8017. The other 2 use `memmove` to move overlapping bytes inside a caller's buffer, one of them unwritten. Click has verified those since it learned `memmove`, so for them this is a new loss.
- Tests and examples (8,000 verdicts): no correct program is lost. The only change is the new regression test.

## Testing

- New mdtests: the wrong program, and a correct twin that must still pass.
- `scripts/check.sh` passes. It skipped the Rust import suite, which needs Charon; CI runs it. Clippy passes with `-D warnings`. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
