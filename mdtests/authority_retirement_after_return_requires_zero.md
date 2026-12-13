# Returning does not establish that the population is empty

The proof owns the authority, but the contract gives no count bound.

```c filename=retire.c
int32* retire(int32* pool) { return pool; }
```

```click
authorized resource slot(pool: int32*, p: int32*) {}
resource control(pool: int32*) {
    owns *pool;
    owns authority(slot(pool, _));
}

verifying "retire.c";

int32* retire(int32* pool) {
    consumes control(pool);
    produces *pool;
    ensures result == pool;
} by {
    unfold(control(pool));
    step_until(function.exit);
    destroy(authority(slot(result, _)));
}
```

```expect
fail: Requires count(slot(...)) == 0 and no outstanding member custody before authority retirement
```
