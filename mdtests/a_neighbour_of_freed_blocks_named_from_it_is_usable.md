# A neighbour of freed blocks named from it is usable

Both blocks are named from `x`. One ends where `x` begins and the other begins
where `x[0..1]` ends.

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
    consumes allocation(x + 1, 8);
    consumes (x + 1)[0..2];
}

int32 f(int32* x) {
    consumes allocation(x - 2, 8);
    consumes (x - 2)[0..2];
    consumes allocation(x + 1, 8);
    consumes (x + 1)[0..2];
    views x[0..1];
    ensures 0 == 0;
}
```

```expect
pass
```
