# Check the steps after a case that starts a routed arm

Click skipped written proof steps here without saying so:

```
if n == 7 {
    step_until(function.exit);
    if o == p { } else { }
    have 1 == 2 by { close(); }     // was never checked
    ...
```

The outer `if` is recorded at the site of the first step in its arm. When that
step is itself an `if` whose arms rejoin, the outer `if` found the inner one's
join, took it for its own and skipped the rest of the arm. An `if` that execution
already routed has no join, so it no longer looks for one.

The function's contract was still checked, so this accepted a wrong proof step,
not a false contract, in the programs tried. A proof with a wrong step in that
place is now refused.

Regression: `the_steps_after_a_case_that_starts_an_arm_are_checked.md`.

Tests: pending; the gate has not finished on this commit.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43Jbae6zgoXs2ih3rSv
