# A freed cell is not dereferenced through another owner after a loop

As `a_freed_cell_is_not_read_through_another_owner_after_a_loop.md`, but `*saved`
does no pointer arithmetic, so the read itself is refused.

```c filename=a_freed_cell_is_not_dereferenced_through_another_owner_after_a_loop.c
struct holder {
    int32* ptr;
};

int32 f(struct holder* h, struct holder* g) {
    int32* saved = h->ptr;
    int32* t = 0;
    int32 i = 0;
    while (i < 1) {
        t = h->ptr;
        h->ptr = g->ptr;
        g->ptr = t;
        i = i + 1;
    }
    free(g->ptr);
    return *saved;
}
```

```click
resource holder(h: struct holder*) {
    owns h->ptr;
    owns allocation(h->ptr, 4);
    owns h->ptr[0..1];
}

verifying "a_freed_cell_is_not_dereferenced_through_another_owner_after_a_loop.c";

int32 f(struct holder* h, struct holder* g) {
    owns holder(h);
    consumes holder(g);
    produces g->ptr;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        decreases 1 - i;
        invariant 0 <= i and i <= 1;
        invariant i == 0 implies h->ptr == saved;
        invariant i == 1 implies g->ptr == saved;
        owns holder(h);
        owns holder(g);
        initialize by close();
        maintain by {
            unfold(holder(h));
            unfold(holder(g));
            have i == 0 by close();
            have h->ptr == saved by close();
            step();
            have t == saved by close();
            let before_first_store = region(8).entry;
            have separate(memory(h->ptr), memory(g->ptr)) by close();
            step();
            have h->ptr == at(before_first_store, g->ptr) by close();
            let before_second_store = region(9).entry;
            step();
            have separate(loop(0).statement(2).footprint, memory(h->ptr)) by {
                deduce(separate(memory(h->ptr), memory(g->ptr)));
            }
            have h->ptr == at(before_second_store, h->ptr) by {
                close();
            }
            fold(holder(h));
            have g->ptr == saved by close();
            fold(holder(g));
            step();
            have i == 1 by close();
            have g->ptr == saved by close();
            close();
        }
    }
    unfold(holder(g));
    have i == 1 by close();
    have g->ptr == saved by close();
    step();
    step();
    close();
}
```

```expect
fail: invalid memory access
```
