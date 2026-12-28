# A folded resource may keep storage its caller gave

The control for `a_folded_resource_may_not_keep_a_dead_local.md`: the cell belongs
to the caller, so it outlives `mk`.

```c filename=a_folded_resource_may_keep_storage_its_caller_gave.c
struct box { int *p; };
void mk(struct box *b, int *a) { *a = 5; b->p = a; }
int use(struct box *b, int *a) { mk(b, a); return *b->p; }
```

```click
verifying "a_folded_resource_may_keep_storage_its_caller_gave.c";

resource boxed(b: struct box*) {
    owns b->p;
    owns *b->p;
    fact *b->p == 5;
}

void mk(struct box* b, int32* a) {
    consumes b->p;
    consumes *a;
    produces boxed(b);
} by {
    step();
    step();
    fold(boxed(b));
    step_until(function.exit);
    close();
}

int32 use(struct box* b, int32* a) {
    consumes b->p;
    consumes *a;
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
pass
```
