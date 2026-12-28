# `loop ensuring` after a `do` loop needs `otherwise` for the last pass's facts

The fact is true, but the loop's last pass establishes it and only an
`otherwise` block carries it to the exit. The report's `help:` line says so.

```c filename=count.c
int count(void) {
    int i = 0;
    do {
        i = i + 1;
    } while (i < 3);
    return i;
}
```

```click
verifying "count.c";
int32 count() {
    ensures result == 3;
} by {
    step_until(loop(0).entry);
    loop ensuring { fact i == 3; } {
        invariant 0 <= i and i < 3;
        decreases 3 - i;
    }
}
```

```expect
fail: `loop ensuring` did not establish fact `i == 3`
```
