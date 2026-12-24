# A point before a `break` names no state when the test can also end the loop

This loop can be left at its `break` or when its test is false. When the test
ends it, the last pass read `i` one below the result: with `n` 1 and `c` 5 the
`if` read 0 and the function returns 1. So after the loop the `if` has no one
state, and the claim about it is refused.

```c filename=break_or_test.c
int seek(int n, int c) {
    int i = 0;
    while (i < n) {
        if (i == c) break;
        i = i + 1;
    }
    return i;
}
```

```click
verifying "break_or_test.c";
int seek(int n, int c) {
    requires 0 <= n;
    ensures at(loop(0).statement(0).entry, i) == result;
} by {
    step_until(loop(0).entry);
    loop {
        invariant 0 <= i and i <= n;
        decreases n - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `loop(0)` can be left on 2 paths, and only 1 of them recorded
```
