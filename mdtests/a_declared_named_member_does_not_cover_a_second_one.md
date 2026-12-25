# A declared named member does not cover a second one

`take` declares the ticket it hands back but creates two, so its caller would
count one ticket too few.

```c filename=pool.c
void take(int *pool) {
}
```

```click
verifying "pool.c";

authorized resource ticket(pool: int32*) {
    field serial: int32;
}

void take(int32* pool) {
    owns authority(ticket(pool));
    requires count(ticket(pool)) < 100;
    produces first: ticket(pool);
} by {
    let first = create(ticket(pool), { serial: 1 });
    let second = create(ticket(pool), { serial: 2 });
    step_until(function.exit);
    close();
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces name: ticket(...)`
```
