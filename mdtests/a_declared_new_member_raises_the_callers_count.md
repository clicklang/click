# A declared new member raises the caller's count

`take` hands its new ticket to the caller, whose count then includes it.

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
    produces ticket(refs);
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
    produces ticket(refs);
    ensures result == 6;
}
```

```expect
pass
```
