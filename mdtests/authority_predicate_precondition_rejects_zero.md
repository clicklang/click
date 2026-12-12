# predicate preconditions cannot silently reset authority counts

The predicate equates the unchanged C counter to a positive authenticated
population. Revealing it must preserve the supplied count and cannot
justify a zero counter.

```c filename=inspect.c
struct pool { int32 checked_out; };
void inspect(struct pool* pool) {}
```

```click
abstract resource available(object: int32);
authorized resource pool_object(pool: struct pool*, object: int32) {
    owns available(object);
}
predicate valid_pool(pool: struct pool*, total: int32) {
    pool->checked_out == total
}
verifying "inspect.c";
void inspect(struct pool* pool) {
    owns pool->checked_out;
    owns authority(pool_object(pool, _));
    requires valid_pool(pool, count(pool_object(pool, _)));
    requires 0 < count(pool_object(pool, _));
    ensures pool->checked_out == 0;
} by {
    reveal(valid_pool(pool, count(pool_object(pool, _))));
}
```

```expect
fail: unclosed goal
```
