# A call cannot use a block while its realloc is undecided

`realloc` may already have freed `p` when `f` passes it to `set`: only comparing
`q` with null tells. The claim is false too: where the block grows in place, `f`
returns 9.

```c filename=a_call_cannot_use_a_block_while_its_realloc_is_undecided.c
void set(int32* p) {
    *p = 9;
}

int32 f() {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    int32* q = realloc(p, 8);
    set(p);
    if (q == 0) { free(p); return 1; }
    int32 r = *q;
    free(q);
    return r;
}
```

```click
verifying "a_call_cannot_use_a_block_while_its_realloc_is_undecided.c";

void set(int32* p) {
    owns p[0..1];
    ensures p[0] == 9;
}

int32 f() {
    ensures result == 0 or result == 1;
}
```

```expect
fail: missing resource fact
```
