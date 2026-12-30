# Bytes the caller keeps stay written at an open index

Nothing says where `x` lies from `p`, but the caller holds `x[0..2]` apart from what the
call takes.

```c filename=t.c
void take(int *q);
int f(int *p, int *x, int j) { take(p); return x[1]; }
```

```click
verifying "t.c";
extern void take(int32* q) { consumes q[0..2]; produces uninitialized(q[0..2]); }
int32 f(int32* p, int32* x, int32 j) {
    requires x == p + j;
    consumes p[0..2];
    owns x[0..2];
    produces uninitialized(p[0..2]);
} by {
    step_until(function.exit);
}
```

```expect
pass
```
