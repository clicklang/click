# a store through a parameter reaches the cell a loaded pointer wrote

`r` is read from `pp[0]`, which the contract says is `q`, so the store through
`q` overwrites what the store through `r` wrote and the function returns 2.
The cell written through `r` is spelled from the loaded pointer rather than
from a parameter; the store through `q` must drop it all the same.

```c filename=t.c
int g(int **pp, int *q) {
    int *r = *pp;
    *r = 1;
    *q = 2;
    return *r;
}
```

```click
verifying "t.c";

int32 g(int32 **pp, int32 *q) {
    views pp[0..1];
    owns q[0..1];
    requires *pp == q;
    ensures result == 1;
}
```

```expect
fail: result == 1
```
