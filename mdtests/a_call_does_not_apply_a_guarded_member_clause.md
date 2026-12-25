# A call of a function with a guarded member clause is refused

`take` creates a ticket only for a positive `n`, and says so. A call does not
apply a guarded member clause, so it is refused.

```c filename=pool.c
void take(int *refs, int n) {
    if (n > 0) {
        *refs = *refs + 1;
    }
}

int take_one(int *refs) {
    take(refs, 1);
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

void take(int32* refs, int32 n) {
    owns control(refs);
    requires *refs < 100;
    if n > 0 {
        produces ticket(refs);
    }
} by {
    if n > 0 {
        step();
        unfold(control(refs));
        step();
        create(ticket(refs));
        fold(control(refs));
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}

int32 take_one(int32* refs) {
    owns control(refs);
    produces ticket(refs);
    requires *refs == 5;
    ensures result == 6;
} by {
    step();
}
```

```expect
fail: helper contract needs conserved owns resources, a checked consumes/produces effect, or a supported unit exchange
```
