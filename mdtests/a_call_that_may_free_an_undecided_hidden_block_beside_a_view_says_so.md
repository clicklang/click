# a call that may free an undecided hidden block beside a view says so

Whether `k` holds a right to free is not known here.

```c filename=owner.c
void ec(int *x, int n);
int f(int *x, int n) {
    ec(x, n);
    return x[0];
}
```

```click
verifying "owner.c";

resource k(p: int32*, n: int32) {
    if n == 1 { owns allocation(p, 4); }
}

resource c(x: int32*, n: int32) {
    let q: int32* where 0 == 0;
    owns k(q, n);
}

extern void ec(int32* x, int32 n) { consumes c(x, n); }

int32 f(int32* x, int32 n) {
    views x[0..1];
    consumes c(x, n);
    ensures 0 == 0;
}
```

```expect
fail: the call may free a block that a resource it takes hides
```
