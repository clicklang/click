# A bare proof `if` at function exit cannot have a shared continuation

The proof has reached function exit, but `close()` is still written after
the bare proof `if`. The same rule applies here as at a live execution
frontier. Each arm is responsible for closing its proof.

```c filename=a_proof_if_after_execution_that_would_fork_is_refused.c
int32 f(int32 n) {
    return n;
}
```

```click
verifying "a_proof_if_after_execution_that_would_fork_is_refused.c";

int32 f(int32 n) {
    requires 0 <= n;
    requires n <= 10;
    ensures result <= 10;
    ensures result >= 0;
} by {
    step_until(function.exit);
    if n < 5 {
        have n <= 10 by close();
    } else {
        have n <= 10 by close();
    }
    close();
}
```

```expect
fail: a proof `if` without `ensuring` finishes its proof in each arm
```
