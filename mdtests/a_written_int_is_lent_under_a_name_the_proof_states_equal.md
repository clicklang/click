# A written int is lent under a name the proof states equal

The `have` puts the two names together, so the write to `r[0]` counts for `q[1]`.

```c filename=t.c
int g(const int *a) {
    return a[0];
}
int f(int *q, int *r, int i) {
    r[0] = 1;
    return g(q + 1);
}
```

```click
verifying "t.c";
int32 g(const int32* a) { views a[0..1]; }
int32 f(int32* q, int32* r, int32 i) {
    requires i == 1;
    requires r == q + i;
    owns q[0..1];
    owns uninitialized(r[0..1]);
} by {
    have r == q + 1 by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
