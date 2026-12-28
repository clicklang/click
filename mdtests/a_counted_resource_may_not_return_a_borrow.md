# A counted resource may not return a borrow

Two units of `ticket(q)` view the cell `wrap` was lent, and nothing says so to
`run`. If `run` accepted them, `set` could write the cell, and `get` returns 7
where the claim says 42.

```c filename=a_counted_resource_may_not_return_a_borrow.c
void wrap(int *q) {}

int get(int *q) {
    return *q;
}

void set(int *q) {
    *q = 7;
}

int run(int *q) {
    *q = 42;
    wrap(q);
    set(q);
    return get(q);
}
```

```click
resource answer(q: int32*) {
    owns *q;
    fact *q == 42;
}

resource ticket(q: int32*) {
    views answer(q);
}

verifying "a_counted_resource_may_not_return_a_borrow.c";

void wrap(int32* q) {
    views answer(q);
    produces 2 of ticket(q);
} by {
    fold(ticket(q));
    fold(ticket(q));
    step_until(function.exit);
    close();
}

int32 get(int32* q) {
    consumes 2 of ticket(q);
    ensures result == 42;
} by {
    unfold(ticket(q));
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

int32 run(int32* q) {
    consumes *q;
    ensures result == 42;
} by {
    step();
    fold(answer(q));
    step();
    step();
    step();
    step();
    close();
}
```

```expect
fail: its body has a `views`, and `from` names the borrow of one resource
```
