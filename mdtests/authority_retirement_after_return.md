# Retire an empty authority through the returned pointer

The last member returns its private memory to the proof. Retirement
uses the resulting zero count and the authority held on that path.
The contract checks consumption of the exact member and retirement
of its governing population.

```c filename=retire.c
int32* retire(int32* pool, int32* p) { return pool; }
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns *p; }

resource control(pool: int32*) {
    owns *pool;
    owns authority(slot(pool, _));
}

verifying "retire.c";

int32* retire(int32* pool, int32* p) {
    consumes control(pool);
    consumes slot(pool, p);
    produces *pool;
    produces *p;
    requires count(slot(pool, _)) == 1;
    ensures result == pool;
} by {
    unfold(control(pool));
    step_until(function.exit);
    destroy(slot(pool, p));
    have count(slot(pool, _)) == 0;
    destroy(authority(slot(result, _)));
}
```

```expect
pass
```
