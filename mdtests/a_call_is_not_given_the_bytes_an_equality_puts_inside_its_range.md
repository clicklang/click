# A call is not given the bytes an equality puts inside its range

`z` names the unwritten `p[1]`. Unfolding gives `f` the whole array, which the
call requires initialized.

```c filename=t.c
int sum(int *q);
int f(int *p, int *z) { return sum(p); }
```

```click
resource ints(q: int32*) { owns q[0..4]; }
verifying "t.c";
extern int32 sum(int32* q) {
    views q[0..4];
}
int32 f(int32* p, int32* z) {
    consumes p[0..1];
    consumes uninitialized(z[0..1]);
    consumes p[2..4];
    requires z == p + 1;
    ensures result == result;
} by {
    fold(ints(p));
    unfold(ints(p));
}
```

```expect
fail: has not initialized every byte
```
