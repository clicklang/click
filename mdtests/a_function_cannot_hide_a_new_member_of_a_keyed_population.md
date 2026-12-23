# A function cannot hide a new member of a keyed population

The count covers every key, so a ticket created under any key must be declared.

```c filename=pool.c
void take(int *refs) {
    *refs = *refs + 1;
}

int after_take(int *refs) {
    take(refs);
    return *refs;
}
```

```click
verifying "pool.c";

authorized resource ticket(refs: int32*, key: int32) {}

resource control(refs: int32*) {
    owns *refs;
    owns authority(ticket(refs, _));
    fact *refs == count(ticket(refs, _));
}

void take(int32* refs) {
    owns control(refs);
    requires *refs < 100;
} by {
    unfold(control(refs));
    step();
    create(ticket(refs, 1));
    fold(control(refs));
    step_until(function.exit);
    close();
}

int32 after_take(int32* refs) {
    owns control(refs);
    requires *refs == 5;
    ensures result == 5;
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces ticket(...)`
```
