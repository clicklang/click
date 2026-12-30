# A call takes no unwritten bytes past an index

The first four elements are written and the rest are not. `p + j + 2` starts
at element 2 or 3, so the second element `take` consumes may be `p[4]`.

```c filename=t.c
void take(int *q);

int f(int *p, int j) {
    take(p + j + 2);
    return p[0];
}
```

```click
verifying "t.c";

extern void take(int32* q) {
    consumes q[0..2];
    produces uninitialized(q[0..2]);
}

int32 f(int32* p, int32 j) {
    requires 0 <= j;
    requires j <= 1;
    consumes p[0..4];
    consumes uninitialized(p[4..8]);
    produces uninitialized(p[0..8]);
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
