# A resource with a field stays usable after a call frees another block

`f` holds the counter beside the block it gives up, so `drop` can't free the
counter, and `bump` may still use it.

```c filename=a_resource_with_a_field_stays_usable_after_a_call_frees_another_block.c
void drop(int *x);
void bump(int *q);
void f(int *p, int *q) {
    drop(p);
    bump(q);
}
```

```click
verifying "a_resource_with_a_field_stays_usable_after_a_call_frees_another_block.c";

resource block(p: int32*) {
    owns p[0..4];
    owns allocation(p, 16);
}

resource counter(q: int32*) {
    field v: int32;
    owns *q;
    fact *q == v;
}

extern void drop(int32* x) { consumes block(x); }
extern void bump(int32* q) { owns c: counter(q); }

void f(int32* p, int32* q) {
    consumes block(p);
    owns c: counter(q);
}
```

```expect
pass
```
