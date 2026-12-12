# Matching the population count cannot substitute a different member

```c filename=issue.c
int32 issue(int32* pool) { return 7; }
```

```click
authorized resource slot(pool: int32*, key: int32) {}
verifying "issue.c";
int32 issue(int32* pool) {
    owns authority(slot(pool, _));
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, result);
} by {
    step_until(function.exit);
    create(slot(pool, 8));
}
```

```expect
fail: Requires produces slot(pool, result)
```
