# A live block leaks when a call throws

`f` frees its block only when `may` returns. When `may` throws, nothing does.

```c filename=a_live_block_leaks_when_a_call_throws.c
void may(int32* x);

int32 f(int32* x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    may(x);
    free(p);
    return 0;
}
```

```click
verifying "a_live_block_leaks_when_a_call_throws.c";

extern void may(int32* x) throws int32 {
    owns x[0];
}

int32 f(int32* x) throws int32 {
    owns x[0];
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
