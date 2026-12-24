# An allocation size the call sets to zero is consumed

`make` writes the size of its block to `*n` and says that it is zero. `drop`
takes that block back.

```c filename=zero.c
int32 *make(int32 *n);
void drop(int32 *p, int32 n);

int32 make_and_drop(int32 *n) {
    int32 *p = make(n);
    drop(p, 0);
    return 1;
}
```

```click
verifying "zero.c";

extern int32 *make(int32 *n) {
    owns n[0..1];
    ensures n[0] == 0;
    allocates(result, n[0]);
}

extern void drop(int32 *p, int32 n) {
    consumes allocation(p, n);
}

int32 make_and_drop(int32 *n) {
    owns n[0..1];
    ensures result == 1;
}
```

```expect
pass
```
