# A count of zero gives a call no hidden block

With `n == 0` the call gets no unit.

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

extern void take(int32* x, int32 n) { consumes n of slot(x); }

int32 f(int32* x, int32 n) {
    requires n == 0;
    views x[0..1];
    consumes n of slot(x);
    ensures 0 == 0;
}
```

```expect
pass
```
