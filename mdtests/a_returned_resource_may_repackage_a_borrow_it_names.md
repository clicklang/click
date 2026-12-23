# A returned resource may repackage a borrow it names

`slot` has the `views` in its own body, so `wrap` can name `reader(q)` as the
borrow it repackages. `run` keeps `*q` lent until `get` consumes the slot, and
writes it afterwards.

```c filename=a_returned_resource_may_repackage_a_borrow_it_names.c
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
    int answer = get(z, q);
    set(q);
    return answer;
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
    views answer(q);
}

verifying "a_returned_resource_may_repackage_a_borrow_it_names.c";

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
    consumes reader(q) as input;
    produces slot(z, q) from input;
} by {
    unfold(reader(q));
    fold(slot(z, q));
    step_until(function.exit);
    close();
}

int32 get(int32* z, int32* q) {
    consumes slot(z, q);
    ensures result == 42;
} by {
    unfold(slot(z, q));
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
    step();
    step();
    close();
}
```

```expect
pass
```
