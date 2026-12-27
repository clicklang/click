# A member is created again once its bytes are written

The control for
[a_member_is_not_created_again_after_its_bytes_are_unwritten.md](a_member_is_not_created_again_after_its_bytes_are_unwritten.md).

```c filename=t.c
struct payload { int value; };

int get(int *pool, struct payload *p) { return p->value; }
void lose(struct payload *p);

int f(void) {
    int pool = 0;
    struct payload first;
    first.value = 1;
    int r = get(&pool, &first);
    lose(&first);
    first.value = 2;
    r = get(&pool, &first);
    return r;
}
```

```click
authorized resource item(pool: int32*, p: struct payload*) { owns *p; }

verifying "t.c";

extern void lose(struct payload* p) { consumes *p; produces uninitialized(*p); }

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
    step();
    step();
    step();
    create(item(&pool, &first));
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
