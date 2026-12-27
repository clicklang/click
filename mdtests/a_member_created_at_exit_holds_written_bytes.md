# A member created at exit holds written bytes

`put` hands its caller a member over bytes it never wrote.

```c filename=t.c
struct payload { int value; };

int get(int *pool, struct payload *p) { return p->value; }

void put(int *pool, struct payload *p) {
    
}

int f(void) {
    int pool = 0;
    struct payload first;
    put(&pool, &first);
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

void put(int32* pool, struct payload* p) {
    owns authority(item(pool, _));
    consumes uninitialized(*p);
    requires defined(count(item(pool, _)) + 1);
    requires count(item(pool, _)) < 100;
    produces item(pool, p);
} by {
    step_until(function.exit);
    create(item(pool, p));
    close();
}

int32 f() {
    ensures result == result;
} by {
    step();
    step();
    create(authority(item(&pool, _)));
    step();
    step();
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
