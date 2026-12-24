# The `loop` rule after a stepped pass cannot read the loop's entry

The rule starts at the header's second arrival, where `i` is already 1. An
invariant that reads `loop(0).entry` there is refused.

```c filename=twice.c
int twice(int *p) {
    *p = 0;
    int i = 0;
    while (i < 2) {
        i = i + 1;
        *p = 3;
    }
    return i;
}
```

```click
verifying "twice.c";
int32 twice(int *p) {
    owns p[0..1];
    ensures result == 2;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        owns p[0..1];
        invariant i <= 2;
        invariant at(loop(0).entry, i) <= i;
        decreases 2 - i;
    }
}
```

```expect
fail: `loop` could not read its clauses
```
