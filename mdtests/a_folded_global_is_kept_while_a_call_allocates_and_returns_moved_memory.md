# A folded global is kept while a call allocates and returns moved memory

`trade` forgets its input, claims the block it allocates, and forgets the memory
it hands back. The caller held `box(&file::s)` throughout, so `s` is still 10.

```c filename=a_folded_global_is_kept_while_a_call_allocates_and_returns_moved_memory.c
int s;
void hide(int *d);
int *trade(int *x);
int *f(int *b) {
    int *w;
    hide(b);
    s = 10;
    w = trade(b);
    return w;
}
```

```click
verifying "a_folded_global_is_kept_while_a_call_allocates_and_returns_moved_memory.c" as file;

abstract resource stash(d: int32*);
resource box(q: int32*) { owns *q; }

extern void hide(int32* d) { consumes *d; produces stash(d); }
extern int32* trade(int32* x) {
    consumes stash(x);
    produces box(x);
    allocates(result, 4);
    produces *result;
    ensures result != 0;
}

int32* f(int32* b) {
    consumes *b;
    consumes box(&file::s);
    produces file::s;
    allocates(result, 4);
    produces *result;
    ensures file::s == 10;
} by {
    step();
    step();
    with (box(&file::s)) { step(); }
    step();
    unfold(box(&file::s));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
