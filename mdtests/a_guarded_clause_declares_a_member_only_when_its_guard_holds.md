# A guarded clause declares a member only when its guard holds

`take` creates a ticket for every `n`, but declares one only for a positive `n`.

```c filename=pool.c
void take(int *pool, int n) {
}
```

```click
verifying "pool.c";

authorized resource ticket(pool: int32*) {}

void take(int32* pool, int32 n) {
    owns authority(ticket(pool));
    requires count(ticket(pool)) < 100;
    if n > 0 {
        produces ticket(pool);
    }
} by {
    if n > 0 {
        create(ticket(pool));
        step_until(function.exit);
        close();
    } else {
        create(ticket(pool));
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: the body creates a member of ticket(...) that the contract does not declare; add `produces ticket(...)`
```
