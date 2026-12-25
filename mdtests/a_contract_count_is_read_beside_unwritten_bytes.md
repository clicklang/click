# A contract count is read beside unwritten bytes

```c filename=quantity.c
struct pool { int32 checked_out; int32 capacity; };
void inspect(struct pool* pool, unsigned char *spare) {}
void reversed(struct pool* pool) {}
```

```click
authorized resource slot(pool: struct pool*) {}
resource control(pool: struct pool*) {
    owns *pool;
    owns authority(slot(pool));
    fact pool->capacity == count(slot(pool));
}
verifying "quantity.c";
void inspect(struct pool* pool, uint8* spare) {
    owns uninitialized(spare[0..4]);
    owns control(pool);
    owns pool->capacity of slot(pool);
    ensures 0 <= pool->capacity;
}
void reversed(struct pool* pool) {
    owns pool->capacity of slot(pool);
    owns control(pool);
    ensures 0 <= pool->capacity;
}
```

```expect
pass
```
