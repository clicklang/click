# A resource fact can count a population whose authority it owns

No member can be created or destroyed while `seen` is folded, because `seen`
holds the authority. After `unfold` the recorded count is still the count.

```c filename=issue.c
void issue(int *pool) { }
```

```click
authorized resource slot(pool: int32*) {}
resource seen(pool: int32*) {
    field n: int32;
    owns authority(slot(pool));
    fact count(slot(pool)) == n;
}

verifying "issue.c";

void issue(int32* pool) {
    owns authority(slot(pool));
    requires defined(count(slot(pool)) + 1);
    requires count(slot(pool)) == 0;
    produces slot(pool);
    ensures count(slot(pool)) == 1;
} by {
    step_until(function.exit);
    let s = fold(seen(pool), { n: 0 });
    unfold(s);
    have count(slot(pool)) == 0 by { close(); }
    create(slot(pool));
    close();
}
```

```expect
pass
```
