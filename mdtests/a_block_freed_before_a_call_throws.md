# A block freed before a call throws

`f` frees its block first, so nothing is live when `may` throws.

```c filename=a_block_freed_before_a_call_throws.c
void may(int32 x);

int32 f(int32 x) {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    free(p);
    may(x);
    return 0;
}
```

```click
verifying "a_block_freed_before_a_call_throws.c";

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
pass
```
