# A folded resource may not keep a local past its function

`mk` folds its local `a` into `boxed(b)` and returns it. `b->p` then points at dead
storage, so `use` reads an object whose lifetime has ended. A function cannot
end the lifetime of a local whose owner it no longer holds.

```c filename=a_folded_resource_may_not_keep_a_dead_local.c
struct box { int *p; };
void mk(struct box *b) { int a; a = 5; b->p = &a; }
int use(struct box *b) { mk(b); return *b->p; }
```

```click
verifying "a_folded_resource_may_not_keep_a_dead_local.c";

resource boxed(b: struct box*) {
    owns b->p;
    owns *b->p;
    fact *b->p == 5;
}

void mk(struct box* b) {
    consumes b->p;
    produces boxed(b);
} by {
    step();
    step();
    step();
    fold(boxed(b));
    step_until(function.exit);
    close();
}

int32 use(struct box* b) {
    consumes b->p;
    produces boxed(b);
    ensures result == 5;
} by {
    step();
    observe(boxed(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: the lifetime of local `a` ends while its complete storage is not owned here
```
