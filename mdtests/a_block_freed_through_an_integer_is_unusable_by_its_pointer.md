# A block freed through an integer is unusable by its pointer

The call frees the block at the address `w`, which is the address of `x`.

```c filename=t.c
void ew(unsigned long w);
int f(int *x, unsigned long w) {
    int c = 0;
    ew(w);
    c = x == 0;
    return c;
}
```

```click
verifying "t.c";

extern void ew(uint64 w) {
    consumes allocation((w as (int32*)), 4);
    consumes (w as (int32*))[0..1];
}

int32 f(int32* x, uint64 w) {
    requires w == address(x);
    consumes allocation((w as (int32*)), 4);
    consumes (w as (int32*))[0..1];
    ensures 0 == 0;
}
```

```expect
fail: use of a pointer into a freed allocation
```
