# A block freed before a call throws is no leak

The true control for `a_live_block_leaks_when_a_call_throws.md`: `f` frees the
block before the call that may throw.

```c filename=a_block_freed_before_a_call_throws_is_no_leak.c
void may(int32* x);

int32 f(int32* x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    free(p);
    may(x);
    return 0;
}
```

```click
verifying "a_block_freed_before_a_call_throws_is_no_leak.c";

extern void may(int32* x) throws int32 {
    owns x[0];
}

int32 f(int32* x) throws int32 {
    owns x[0];
}
```

```expect
pass
```
