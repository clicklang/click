# A value returned after a `break` that wrote it is the written one

The function returns `*p` after the loop. On the `break` that is -1, whatever the
invariant says about the pass that did not run.

```c filename=a_value_returned_after_a_break_that_wrote_it_is_the_written_one.c
int f(int *p, int n) {
    while (n) {
        *p = -1;
        break;
    }
    return *p;
}
```

```click
verifying "a_value_returned_after_a_break_that_wrote_it_is_the_written_one.c";

int32 f(int32* p, int32 n) {
    requires 0 <= *p;
    owns *p;
    ensures 0 <= result;
} by {
    loop {
        decreases 1;
        invariant 0 <= *p;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
