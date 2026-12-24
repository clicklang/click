# A consumed named member does not cover a new one

`swap` spends the ticket it was given and creates another it does not mention,
so its caller would count one ticket too few.

```c filename=pool.c
void swap(int *pool) {
}
```

```click
verifying "pool.c";

authorized resource ticket(pool: int32*) {
    field serial: int32;
}

void swap(int32* pool) {
    owns authority(ticket(pool));
    requires count(ticket(pool)) < 100;
    consumes old_one: ticket(pool);
} by {
    destroy(old_one);
    let new_one = create(ticket(pool), { serial: 2 });
    step_until(function.exit);
    close();
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces name: ticket(...)`
```
