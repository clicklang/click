# Bytes beside those a call took stay written under an index

The call takes `x[0..2]`, named `p + 4`, and leaves `x[2]` alone.

```c filename=t.c
void take(int *q);
int f(int *p, int *x, int j) { take(p + 4); return x[2]; }
```

```click
verifying "t.c";
extern void take(int32* q) { consumes q[0..2]; produces uninitialized(q[0..2]); }
int32 f(int32* p, int32* x, int32 j) {
    requires j == 4;
    requires x == p + j;
    consumes x[0..4];
    produces uninitialized(x[0..4]);
} by {
    step_until(function.exit);
}
```

```expect
pass
```
