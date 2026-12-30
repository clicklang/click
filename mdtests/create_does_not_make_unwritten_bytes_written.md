# `create` does not make unwritten bytes written

Whoever opens an authorized member reads what its body claims, so `create` asks
for written bytes as `fold` does. Nothing wrote `first`.

```c filename=t.c
struct payload { int value; };

int get(int *pool, struct payload *p) { return p->value; }

int f(void) {
    int pool = 0;
    struct payload first;
    int r = get(&pool, &first);
    return r;
}
```

```click
authorized resource item(pool: int32*, p: struct payload*) { owns *p; }

verifying "t.c";

int32 get(int32* pool, struct payload* p) {
    owns item(pool, p);
    ensures result == result;
} by {
    with(item(pool, p)) { step(); }
    close();
}

int32 f() {
    ensures result == result;
} by {
    step();
    step();
    step();
    create(authority(item(&pool, _)));
    create(item(&pool, &first));
    step();
    step();
    destroy(item(&pool, &first));
    destroy(authority(item(&pool, _)));
    step_until(function.exit);
    close();
}
```

```expect
fail: `create` of `item` holds memory as initialized that this function has not initialized
```
