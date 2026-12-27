# `create` of a written member lends its value

The control for
[create_does_not_make_unwritten_bytes_written.md](create_does_not_make_unwritten_bytes_written.md).

```c filename=t.c
struct payload { int value; };

int get(int *pool, struct payload *p) { return p->value; }

int f(void) {
    int pool = 0;
    struct payload first;
    first.value = 1;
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
pass
```
