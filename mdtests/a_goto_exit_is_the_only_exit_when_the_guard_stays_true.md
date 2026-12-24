# A `goto` exit is the only exit when the guard stays true

The guard is true at loop entry and after every pass that returns to the head,
because the `goto` leaves at `i == 3`. The loop has no exit at a false guard, so
the proof resumes only at the label.

```c filename=goto_only_exit.c
int32 f() {
    int32 i = 0;
    while (i < 10) {
        if (i == 3) goto out;
        i++;
    }
    return 1;
out:
    return 2;
}
```

```click
verifying "goto_only_exit.c";

int32 f() {
    ensures result == 2;
} by {
    step(); step();
    loop {
        invariant i >= 0 and i <= 3;
        decreases 10 - i;
    }
}
```

```expect
pass
```
