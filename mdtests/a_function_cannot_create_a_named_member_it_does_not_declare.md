# A function cannot create a named member it does not declare

A member with fields is declared with a name. Without that clause the caller
would keep the old count.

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
} by {
    let made = create(ticket(pool), { serial: 1 });
    step_until(function.exit);
    close();
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces name: ticket(...)`
```
