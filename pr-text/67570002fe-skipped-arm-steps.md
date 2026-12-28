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

The function's contract was still checked: none of 1,680 programs with a false
contract was accepted, before or after. A proof with a wrong step in that place
is now refused. Some correct proofs that were refused now verify, because the
closing step of a `with` still open at the exit was skipped too.

Regression: `the_steps_after_a_case_that_starts_an_arm_are_checked.md`.

`scripts/check.sh` and Clippy pass on 67570002fe. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43Jbae6zgoXs2ih3rSv
