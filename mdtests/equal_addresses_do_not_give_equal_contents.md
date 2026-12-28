# Equal integer addresses do not give equal contents

Equal addresses do not make equal pointers: the block behind `p` may have been
freed and its address reused, or `p` may be one past another object. Reads are
equal when the pointers are.

```c filename=equal_addresses.c
int same(double *p, double *q) { return 0; }
```

```click
verifying "equal_addresses.c";

int32 same(double *p, double *q) {
    requires address(p) == address(q);
    ensures p[0] == q[0];
}
```

```expect
fail: ensures p[0] == q[0]
```
