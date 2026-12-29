# A call may free a hidden block it gets on a condition

Nothing says whether `n == 1`, and `q` may be `x`.

```c filename=t.c
void take(int *x, int n);
int f(int *x, int n) {
    take(x, n);
    return x[0];
}
```

```click
verifying "t.c";

resource part(p: int32*, n: int32) {
    if n == 1 {
        owns allocation(p, 4);
    }
}

resource slot(x: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns part(q, n);
}

extern void take(int32* x, int32 n) { consumes slot(x, n); }

int32 f(int32* x, int32 n) {
    views x[0..1];
    consumes slot(x, n);
    ensures 0 == 0;
}
```

```expect
fail: requires an explicit prerequisite proof (verified call allocation retirement separation)
```
