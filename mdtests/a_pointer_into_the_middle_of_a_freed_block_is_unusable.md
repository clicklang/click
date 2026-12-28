# A pointer into the middle of a freed block is unusable

The contract names the block from a pointer inside it.

```c filename=t.c
void ec(int *x);
int f(int *x) {
    int c = 0;
    ec(x);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

extern void ec(int32* x) {
    consumes allocation(x - 1, 8);
    consumes (x - 1)[0..2];
}

int32 f(int32* x) {
    consumes allocation(x - 1, 8);
    consumes (x - 1)[0..2];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
