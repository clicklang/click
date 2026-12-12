# Nested predicates preserve the count supplied at entry

The wrapper passes its count argument to the inner predicate. Revealing
both relates the unchanged C counter to the positive entry count.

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
predicate wrapped_valid_pool(pool: struct pool*, total: int32) {
    valid_pool(pool, total)
}
verifying "inspect.c";
void inspect(struct pool* pool) {
    owns pool->checked_out;
    owns authority(pool_object(pool, _));
    requires wrapped_valid_pool(pool, count(pool_object(pool, _)));
    requires 0 < count(pool_object(pool, _));
    ensures 0 < pool->checked_out;
} by {
    reveal(at(function.entry, wrapped_valid_pool(pool, count(pool_object(pool, _)))));
    reveal(at(function.entry, valid_pool(pool, count(pool_object(pool, _)))));
    have 0 < pool->checked_out by {
        rewrite(pool->checked_out, count(pool_object(pool, _)));
        close();
    }
}
```

```expect
pass
```
