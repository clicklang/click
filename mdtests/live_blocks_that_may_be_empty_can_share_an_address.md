# Live blocks that may be empty can share an address

With `n == 0` both blocks are empty, and an allocator may return one address for
both. `live_blocks_the_caller_knows_are_nonempty_differ.md` is the control.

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
    requires n >= 0;
    allocates(result, n);
}

extern void drop(int32* p, int32 n) { consumes allocation(p, n); }

int32 f(int32 n) {
    requires n >= 0;
    ensures result == 0;
}
```

```expect
fail: result == 0
```
