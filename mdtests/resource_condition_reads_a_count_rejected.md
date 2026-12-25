# A resource condition cannot read a population count

`fold` would pack nothing while the count is 0, and `unfold` would hand out
`p[0..1]` once the count is 1. The contract gives no permission on `p`, so the
store must be refused.

```c filename=issue.c
void issue(int *pool, int *p) { p[0] = 5; }
```

```click
authorized resource slot(pool: int32*) {}
resource late(pool: int32*, p: int32*) {
    if count(slot(pool)) == 1 { owns p[0..1]; }
}

verifying "issue.c";

void issue(int32* pool, int32* p) {
    owns authority(slot(pool));
    requires defined(count(slot(pool)) + 1);
    requires count(slot(pool)) == 0;
    produces slot(pool);
    ensures p[0] == 5;
} by {
    fold(late(pool, p));
    create(slot(pool));
    unfold(late(pool, p));
    step_until(function.exit);
    close();
}
```

```expect
fail: resource `late` condition reads `count(slot(pool))`, but its body does not own the authority for that population
```
