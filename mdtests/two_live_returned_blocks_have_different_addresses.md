# Two live returned blocks have different addresses

`mk` returns a block with `allocates` and no readable cell. The caller still
holds both allocations at the comparison, so both blocks are live and nonempty,
and their addresses differ.

```c filename=returned_blocks.c
int *mk(int n);
void drop(int *p, int n);

int f(void) {
    int *a = mk(4);
    int *b = mk(4);
    int same = a == b;
    int same_word = (unsigned long)a == (unsigned long)b;
    drop(a, 4);
    drop(b, 4);
    return same + same_word;
}
```

```click
verifying "returned_blocks.c";

extern int32* mk(int32 n) {
    requires n >= 0;
    allocates(result, n);
    produces uninitialized(result[0..n / 4]);
}

extern void drop(int32* p, int32 n) {
    consumes allocation(p, n);
    consumes uninitialized(p[0..n / 4]);
}

int32 f() { ensures result == 0; }
```

```expect
pass
```
