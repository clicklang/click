# a call that takes two units may free the block still viewed

The right to free is all that a unit holds, so the block may be the one viewed
at `x`. The refusal says so.

```c filename=owner.c
void ec(int *x);
int f(int *x) {
    ec(x);
    return x[0];
}
```

```click
verifying "owner.c";

resource c(x: int32*) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
}

extern void ec(int32* x) { consumes 2 of c(x); }

int32 f(int32* x) {
    views x[0..1];
    consumes 2 of c(x);
    ensures 0 == 0;
}
```

```expect
fail: the call may free a block that a resource it takes hides
```
