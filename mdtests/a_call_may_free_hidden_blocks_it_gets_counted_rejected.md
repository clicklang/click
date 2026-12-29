# A call may free hidden blocks it gets counted

`q` of either unit may be `x`.

```c filename=t.c
void take(int *x, int n);
int f(int *x, int n) {
    take(x, n);
    return x[0];
}
```

```click
verifying "t.c";

resource slot(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
}

extern void take(int32* x, int32 n) { consumes 2 of slot(x); }

int32 f(int32* x, int32 n) {
    views x[0..1];
    consumes 2 of slot(x);
    ensures 0 == 0;
}
```

```expect
fail: requires an explicit prerequisite proof (verified call allocation retirement separation)
```
