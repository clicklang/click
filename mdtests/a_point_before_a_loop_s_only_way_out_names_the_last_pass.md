# A point before a loop's only way out names the last pass

This loop has no test, so its `break` is its only way out. After the loop the
`if` names the pass that left, and that pass read the `i` the function
returns.

```c filename=only_break.c
int seek(int n) {
    int i = 0;
    for (;;) {
        if (i == n) break;
        i = i + 1;
    }
    return i;
}
```

```click
verifying "only_break.c";
int seek(int n) {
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
pass
```
