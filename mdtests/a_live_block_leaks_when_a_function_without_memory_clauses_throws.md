# A live block leaks when a function without memory clauses throws

`f` owns and views nothing. When `may` throws, the block it allocated is never
freed.

```c filename=a_live_block_leaks_when_a_function_without_memory_clauses_throws.c
void may(int32 x);

int32 f(int32 x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    may(x);
    free(p);
    return 0;
}
```

```click
verifying "a_live_block_leaks_when_a_function_without_memory_clauses_throws.c";

extern void may(int32 x) throws int32 {
    ensures true;
    exceptional ensures true;
}

int32 f(int32 x) throws int32 {
    ensures result == 0;
    exceptional ensures true;
}
```

```expect
fail: live allocation obligation was neither returned nor freed
```
