# A function may create and destroy the same members

The tickets `borrow` creates are gone again when it returns, so its contract has
nothing to declare, for one ticket or for `n`.

```c filename=pool.c
void borrow(int *refs) {
    *refs = *refs + 1;
    *refs = *refs - 1;
}

void borrow_many(int *refs, int n) {
    *refs = *refs + n;
    *refs = *refs - n;
}
```

```click
verifying "pool.c";

authorized resource ticket(refs: int32*) {}

resource control(refs: int32*) {
    owns *refs;
    owns authority(ticket(refs));
    fact *refs == count(ticket(refs));
}

void borrow(int32* refs) {
    owns control(refs);
    requires *refs < 100;
} by {
    unfold(control(refs));
    step();
    create(ticket(refs));
    step();
    destroy(ticket(refs));
    fold(control(refs));
    step_until(function.exit);
    close();
}

void borrow_many(int32* refs, int32 n) {
    owns control(refs);
    requires 0 <= n and n < 100;
    requires *refs < 100;
} by {
    unfold(control(refs));
    step();
    create(n of ticket(refs));
    step();
    destroy(n of ticket(refs));
    fold(control(refs));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
