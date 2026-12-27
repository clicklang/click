# A pointer at the end of a freed block named from it is unusable

The block at `x - 2` ends at `x`. Nothing says that `x` is in a live object, so it
may be the end pointer of the freed block.

```c filename=t.c
void ec(int *x);
int f(int *x) {
    ec(x);
    return x == 0;
}
```

```click
verifying "t.c";

extern void ec(int32* x) {
    consumes allocation(x - 2, 8);
    consumes (x - 2)[0..2];
}

int32 f(int32* x) {
    consumes allocation(x - 2, 8);
    consumes (x - 2)[0..2];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
