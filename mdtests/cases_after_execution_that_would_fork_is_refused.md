# Bare `cases` after return refuses a written continuation

The same finishing rule applies at function exit, even when the current
facts already decide which arm runs.

```c filename=cases_after_execution_that_would_fork_is_refused.c
int32 f(int32 x) {
    return x;
}
```

```click
verifying "cases_after_execution_that_would_fork_is_refused.c";

int32 f(int32 x) {
    requires x == 1;
    ensures result >= 1;
} by {
    step_until(function.exit);
    cases {
        x == 1 => { }
        x == 2 => { }
    }
    close();
}
```

```expect
fail: a proof `cases` without `ensuring` finishes its proof in each arm
```
