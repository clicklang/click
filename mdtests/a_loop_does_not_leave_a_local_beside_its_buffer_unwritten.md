# A loop does not leave a local beside its buffer unwritten

No resource holds `other` where a pass ends, so the head still takes it as
written, but `step` hands it back unwritten.

```c filename=a.c
void step(int *cells);
int f(int n) {
    int other[4];
    int i;
    other[2] = 1;
    other[3] = 1;
    for (i = 0; i < n; i++) {
        step(other);
    }
    return other[2];
}
```

```click
extern void step(int32* cells) {
    consumes uninitialized(cells[2..4]);
    produces uninitialized(cells[2..4]);
}

verifying "a.c";
int32 f(int32 n) {
    requires 0 <= n;
    ensures result == result;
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
fail: loop state join changes heap allocation lifetime
```
