# `from` does not cover a borrow inside an owned resource

`from input` says that `both` borrows `*q`. It says nothing about the borrow of
`*r` that `both` holds through `reader(r)`. If `run` accepted that, `set` could
write the cell, and `get` returns 7 where the claim says 42.

```c filename=from_does_not_cover_a_borrow_inside_an_owned_resource.c
void mix(int *z, int *q, int *r) {}

void set(int *r) {
    *r = 7;
}

int get(int *z, int *q, int *r) {
    return *r;
}

int run(int *z, int *q, int *r) {
    *z = 0;
    *q = 1;
    *r = 42;
    mix(z, q, r);
    set(r);
    return get(z, q, r);
}
```

```click
resource answer(r: int32*) {
    owns *r;
    fact *r == 42;
}

resource reader(r: int32*) {
    views answer(r);
}

resource both(z: int32*, q: int32*, r: int32*) {
    owns *z;
    views *q;
    owns reader(r);
}

verifying "from_does_not_cover_a_borrow_inside_an_owned_resource.c";

void mix(int32* z, int32* q, int32* r) {
    consumes *z;
    views *q as input;
    views answer(r);
    produces both(z, q, r) from input;
} by {
    fold(reader(r));
    fold(both(z, q, r));
    step_until(function.exit);
    close();
}

int32 get(int32* z, int32* q, int32* r) {
    consumes both(z, q, r);
    ensures result == 42;
} by {
    unfold(both(z, q, r));
    unfold(reader(r));
    observe(answer(r));
    step();
    close();
}

void set(int32* r) {
    consumes answer(r);
    produces *r;
} by {
    unfold(answer(r));
    step();
    step();
    close();
}

int32 run(int32* z, int32* q, int32* r) {
    requires separate(memory(r[0..1]), memory(z[0..1]));
    requires separate(memory(q[0..1]), memory(z[0..1]));
    requires separate(memory(q[0..1]), memory(r[0..1]));
    requires separate(memory(r[0..1]), memory(z[0..1]) * memory(q[0..1]));
    consumes *z;
    consumes *q;
    consumes *r;
    ensures result == 42;
} by {
    step();
    step();
    step();
    fold(answer(r));
    step();
    step();
    step();
    step();
    close();
}
```

```expect
fail: a resource inside it has a `views`
```
