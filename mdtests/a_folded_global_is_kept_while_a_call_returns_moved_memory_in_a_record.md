# A folded global is kept while a call returns moved memory in a record

The caller holds `box(&file::s)` across `pass`, so the call cannot write `s`.
`pass` forgets its inputs, creates the record it returns, and forgets the memory
it hands back. The read of `s` is carried back over all three.

```c filename=a_folded_global_is_kept_while_a_call_returns_moved_memory_in_a_record.c
int s;
struct slot { int *p; };
void hide(int *d);
struct slot pass(struct slot x);
int f(int *b) {
    struct slot w;
    hide(b);
    s = 10;
    w.p = b;
    w = pass(w);
    return s;
}
```

```click
verifying "a_folded_global_is_kept_while_a_call_returns_moved_memory_in_a_record.c" as file;

abstract resource stash(d: int32*);
resource box(q: int32*) { owns *q; }

extern void hide(int32* d) { consumes *d; produces stash(d); }
extern struct slot pass(struct slot x) {
    consumes stash(x.p);
    produces box(result.p);
    ensures result == x;
}

int32 f(int32* b) {
    consumes *b;
    consumes box(&file::s);
    ensures result == 10;
} by {
    step();
    step();
    with (box(&file::s)) { step(); }
    step();
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
