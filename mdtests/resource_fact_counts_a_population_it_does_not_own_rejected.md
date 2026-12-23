# A resource fact cannot count a population it does not own

`seen` does not own `authority(slot(pool))`, so `create(slot(pool))` can run
while it is folded. Unfolding it would then state the old count about the new
population, which proves `0 == 1`.

```c filename=issue.c
void issue(int *pool) { }
```

```click
authorized resource slot(pool: int32*) {}
resource seen(pool: int32*) {
    field n: int32;
    fact count(slot(pool)) == n;
}

verifying "issue.c";

void issue(int32* pool) {
    owns authority(slot(pool));
    requires defined(count(slot(pool)) + 1);
    requires count(slot(pool)) == 0;
    produces slot(pool);
    ensures 0 == 1;
} by {
    step_until(function.exit);
    let s = fold(seen(pool), { n: 0 });
    create(slot(pool));
    unfold(s);
    have count(slot(pool)) == 0 by { close(); }
    close();
}
```

```expect
fail: resource `seen` fact reads `count(slot(pool))`, but its body does not own the authority for that population
```
