# Live blocks the caller knows are nonempty differ

`mk` allows an empty block, but `f` passes a positive size. Both blocks are live
and nonempty where they are compared, so their addresses differ.
`live_blocks_that_may_be_empty_can_share_an_address.md` drops the bound.

```c filename=sized_blocks.c
int *mk(int n);
void drop(int *p, int n);

int f(int n) {
    int *a = mk(n);
    int *b = mk(n);
    int same = a == b;
    int same_word = (unsigned long)a == (unsigned long)b;
    drop(a, n);
    drop(b, n);
    return same + same_word;
}
```

```click
verifying "sized_blocks.c";

extern int32* mk(int32 n) {
    requires n >= 4;
    allocates(result, n);
    produces uninitialized(result[0..1]);
}

extern void drop(int32* p, int32 n) {
    consumes allocation(p, n);
    consumes uninitialized(p[0..1]);
}

int32 f(int32 n) {
    requires n >= 4;
    ensures result == 0;
}
```

```expect
pass
```
