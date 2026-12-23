# A function cannot create a member its contract does not declare

A caller reads a contract that names no ticket as leaving their number unchanged.
`take` creates one, so `after_take` would verify `result == 5` and return 6. The
form that declares the ticket is
[a_declared_new_member_raises_the_callers_count.md](a_declared_new_member_raises_the_callers_count.md).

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

authorized resource ticket(refs: int32*) {}

resource control(refs: int32*) {
    owns *refs;
    owns authority(ticket(refs));
    fact *refs == count(ticket(refs));
}

void take(int32* refs) {
    owns control(refs);
    requires *refs < 100;
} by {
    unfold(control(refs));
    step();
    create(ticket(refs));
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
