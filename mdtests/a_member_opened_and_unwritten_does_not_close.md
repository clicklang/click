# A member opened and unwritten does not close

The member was created over written bytes, and `lose` leaves them unwritten while
it is open.

```c filename=t.c
struct payload { int value; };

int get(int *pool, struct payload *p) { return p->value; }
void lose(struct payload *p);

int f(void) {
    int pool = 0;
    struct payload first;
    first.value = 1;
    lose(&first);
    int r = get(&pool, &first);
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
    with(item(&pool, &first)) { step(); }
    step();
    step();
    destroy(item(&pool, &first));
    destroy(authority(item(&pool, _)));
    step_until(function.exit);
    close();
}
```

```expect
fail: closing `with(item(&pool, &first))` holds `first` as initialized memory
```
