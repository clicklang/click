# A guarded clause declares a conditional member

`take` creates a ticket only for a positive `n`, and says so.

```c filename=pool.c
void take(int *refs, int n) {
    if (n > 0) {
        *refs = *refs + 1;
    }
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
```

```expect
pass
```
