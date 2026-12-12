# A checked-only step until can stay at the current point

Both a statement entry and the function exit can already be the current point.
These requests need no execution steps.

```c filename=one.c
int one(int unused) {
    return 1;
}
```

```click checked-only
verifying "one.c";

int one(int unused) {
    ensures result == 1;
} by {
    step_until(region(0).entry);
    step();
    step_until(function.exit);
    close();
}

termination by {
    check_termination_local("one");
    check_termination_component("one", normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
