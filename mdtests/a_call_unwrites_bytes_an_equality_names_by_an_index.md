# A call unwrites bytes an equality names by an index

`x` is `p + 4` only because `j` is 4. The call takes the bytes as `p + 4` and may leave
them unwritten, so they are unwritten under `x` too.

```c filename=t.c
void take(int *q);
int f(int *p, int *x, int j) { take(p + 4); return x[0]; }
```

```click
verifying "t.c";
extern void take(int32* q) { consumes q[0..2]; produces uninitialized(q[0..2]); }
int32 f(int32* p, int32* x, int32 j) {
    requires j == 4;
    requires x == p + j;
    consumes x[0..2];
    produces uninitialized(x[0..2]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
