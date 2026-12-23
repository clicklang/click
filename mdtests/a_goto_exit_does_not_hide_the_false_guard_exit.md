# A `goto` exit does not hide the exit at a false guard

The guard is true at loop entry, but a later pass makes it false. The loop then
leaves at its head, and `f(0)` returns 1. The `goto` is one more way out, not
the only one.

```c filename=goto_and_guard_exit.c
int32 f(int32 c) {
    int32 i = 0;
    while (i < 10) {
        if (c == 5) goto out;
        i++;
    }
    return 1;
out:
    return 2;
}
```

```click
verifying "goto_and_guard_exit.c";

int32 f(int32 c) {
    ensures result == 2;
} by {
    step(); step();
    loop {
        invariant i >= 0 and i <= 10;
        decreases 10 - i;
    }
}
```

```expect
fail: needed to select the safe statement transition
```
