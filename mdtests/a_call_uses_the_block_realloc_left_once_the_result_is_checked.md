# A call uses the block realloc left once the result is checked

The true control for `a_call_cannot_use_a_block_while_its_realloc_is_undecided.md`.
A null result gives `f` the old block back; any other gives it the new one.

```c filename=a_call_uses_the_block_realloc_left_once_the_result_is_checked.c
void set(int32* p) {
    *p = 9;
}

int32 f() {
    int32* p = malloc(4);
    if (p == 0) { return 0; }
    *p = 1;
    int32* q = realloc(p, 8);
    if (q == 0) {
        set(p);
        int32 old = *p;
        free(p);
        return old;
    }
    set(q);
    int32 r = *q;
    free(q);
    return r;
}
```

```click
verifying "a_call_uses_the_block_realloc_left_once_the_result_is_checked.c";

void set(int32* p) {
    owns p[0..1];
    ensures p[0] == 9;
}

int32 f() {
    ensures result == 0 or result == 9;
}
```

```expect
pass
```
