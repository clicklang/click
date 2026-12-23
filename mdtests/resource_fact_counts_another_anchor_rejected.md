# Owning the authority for one population does not cover another

`seen` owns the authority for the slots of `other`, but its fact counts the
slots of `pool`. Those can change while `seen` is folded.

```c filename=issue.c
void issue(int *pool, int *other) { }
```

```click
authorized resource slot(pool: int32*) {}
resource seen(pool: int32*, other: int32*) {
    field n: int32;
    owns authority(slot(other));
    fact count(slot(pool)) == n;
}

verifying "issue.c";

void issue(int32* pool, int32* other) {
    owns authority(slot(other));
    owns authority(slot(pool));
    requires defined(count(slot(pool)) + 1);
    requires count(slot(pool)) == 0;
    produces slot(pool);
    ensures 0 == 1;
} by {
    step_until(function.exit);
    let s = fold(seen(pool, other), { n: 0 });
    create(slot(pool));
    unfold(s);
    have count(slot(pool)) == 0 by { close(); }
    close();
}
```

```expect
fail: resource `seen` fact reads `count(slot(pool))`, but its body does not own the authority for that population
```
