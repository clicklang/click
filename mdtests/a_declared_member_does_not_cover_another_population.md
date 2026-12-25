# A declared member does not cover another population

`take` declares the `badge` it creates but not the `ticket`.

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

authorized resource badge(refs: int32*) {}

void take(int32* refs) {
    owns control(refs);
    owns authority(badge(refs));
    requires *refs < 100;
    requires count(badge(refs)) < 100;
    produces badge(refs);
} by {
    unfold(control(refs));
    step();
    create(ticket(refs));
    fold(control(refs));
    create(badge(refs));
    step_until(function.exit);
    close();
}

int32 after_take(int32* refs) {
    owns control(refs);
    owns authority(badge(refs));
    requires *refs == 5;
    requires count(badge(refs)) < 100;
    produces badge(refs);
    ensures result == 5;
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces ticket(...)`
```
