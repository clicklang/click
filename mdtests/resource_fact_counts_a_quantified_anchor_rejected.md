# A quantifier that reuses a parameter name does not borrow its authority

The `pool` in `count(slot(pool))` is the quantified one. The body owns the
authority for the parameter `pool`, which is another population.

```c filename=issue.c
void none(void) { }
```

```click
authorized resource slot(pool: int32*) {}
resource seen(pool: int32*, other: int32*) {
    field n: int32;
    owns authority(slot(pool));
    fact forall (pool: int32*) { pool == other implies count(slot(pool)) == n };
}

verifying "issue.c";

void none() { ensures 0 == 0; } by { step_until(function.exit); close(); }
```

```expect
fail: resource `seen` fact reads `count(slot(pool))`, but its body does not own the authority for that population
```
