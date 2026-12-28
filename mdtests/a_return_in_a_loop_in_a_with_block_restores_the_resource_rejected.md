# A `return` in a loop in a `with` block must restore the resource

One path returns from the loop with `p[0]` at 3 while `two(p)` is open. The
end of the block restores the resource only on the path that reaches it, so
the returning path is refused.

```c filename=fill.c
int fill(int *p, int n) {
    while (1) {
        p[0] = 3;
        if (n) return 1;
        p[0] = 2;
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

int32 fill(int32* p, int32 n) {
    owns two(p);
    ensures result == 0 or result == 1;
} by {
    with(two(p)) { loop { decreases 1; } }
    step_until(function.exit);
    close();
}
```

```expect
fail: an opened resource body must be restored with fold
```
