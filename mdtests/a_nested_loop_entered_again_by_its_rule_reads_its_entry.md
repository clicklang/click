# A nested loop entered again by its rule reads its entry

The first outer pass steps the inner loop back to its header. The second enters
it anew, so the `loop` rule there may read `loop(1).entry` in an invariant.

```c filename=nested.c
int nested(void) {
    int j = 0;
    int i = 0;
    while (i < 2) {
        j = i;
        while (j < 1) {
            j = j + 1;
        }
        i = i + 1;
    }
    return i;
}
```

```click
verifying "nested.c";
int32 nested() {
    ensures result == 2;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant j == 1;
        invariant at(loop(1).entry, j) == j;
        decreases 1 - j;
    }
}
```

```expect
pass
```
