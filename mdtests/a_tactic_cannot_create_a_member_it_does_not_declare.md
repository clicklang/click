# A tactic cannot create a member it does not declare

A proof reads a tactic's contract as it reads a function's. `record` creates a
ticket and does not say so, so the count would stay at 5 while the program
returns 6.

```c filename=pool.c
int take(int *refs) {
    *refs = *refs + 1;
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

tactic record(refs: int32*) {
    owns *refs;
    owns authority(ticket(refs));
    requires *refs == count(ticket(refs)) + 1;
    requires *refs < 100;
    ensures *refs == count(ticket(refs));
    ensures *refs == old(*refs);
} by {
    create(ticket(refs));
}

int32 take(int32* refs) {
    owns control(refs);
    requires *refs == 5;
    ensures result == 5;
} by {
    unfold(control(refs));
    step();
    record(refs);
    step();
    fold(control(refs));
    close();
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces ticket(...)`
```
