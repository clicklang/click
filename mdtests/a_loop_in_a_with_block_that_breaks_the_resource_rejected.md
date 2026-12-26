# A loop in a `with` block that breaks the resource is refused

The loop leaves `p[0]` at 3, so `two(p)` cannot be restored at the end of the
block.

```c filename=fill.c
int fill(int *p) {
    while (1) {
        p[0] = 3;
        break;
    }
    return 0;
}
```

```click
verifying "fill.c";

resource two(p: int32*) {
    owns *p;
    fact *p == 2;
}

int32 fill(int32* p) {
    owns two(p);
    ensures result == 0;
} by {
    with(two(p)) { loop { decreases 1; } }
    step_until(function.exit);
    close();
}
```

```expect
fail: `fold(two(p))` requires an exact body fact
```
