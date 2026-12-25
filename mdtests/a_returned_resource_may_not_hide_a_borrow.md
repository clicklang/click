# A returned resource may not hide a borrow

`wrap` consumes `reader(q)`, which ends `run`'s hold on `q`, and returns it
inside `slot(z, q)`. If `run` accepted that, `set` could write the cell `slot`
still views, and `get` returns 7 where the claim says 42.

```c filename=a_returned_resource_may_not_hide_a_borrow.c
void lend(int *q) {}
void wrap(int *z, int *q) {}

int get(int *z, int *q) {
    return *q;
}

void set(int *q) {
    *q = 7;
}

int run(int *z, int *q) {
    *z = 0;
    *q = 42;
    lend(q);
    wrap(z, q);
    set(q);
    return get(z, q);
}
```

```click
resource answer(q: int32*) {
    owns *q;
    fact *q == 42;
}

resource reader(q: int32*) {
    views answer(q);
}

resource slot(z: int32*, q: int32*) {
    owns *z;
    owns reader(q);
}

verifying "a_returned_resource_may_not_hide_a_borrow.c";

void lend(int32* q) {
    views answer(q) as input;
    produces reader(q) from input;
} by {
    fold(reader(q));
    step_until(function.exit);
    close();
}

void wrap(int32* z, int32* q) {
    consumes *z;
    consumes reader(q);
    produces slot(z, q);
} by {
    fold(slot(z, q));
    step_until(function.exit);
    close();
}

int32 get(int32* z, int32* q) {
    consumes slot(z, q);
    ensures result == 42;
} by {
    unfold(slot(z, q));
    unfold(reader(q));
    observe(answer(q));
    step();
    close();
}

void set(int32* q) {
    consumes answer(q);
    produces *q;
} by {
    unfold(answer(q));
    step();
    step();
    close();
}

int32 run(int32* z, int32* q) {
    requires separate(memory(q[0..1]), memory(z[0..1]));
    consumes *z;
    consumes *q;
    ensures result == 42;
} by {
    step();
    step();
    fold(answer(q));
    step();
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
