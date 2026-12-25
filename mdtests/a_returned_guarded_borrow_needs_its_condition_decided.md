# A returned guarded borrow needs its condition decided

`slot` views `answer(q)` only when `n != 0`, and `run` does not know `n` when it
calls `wrap`. If `run` accepted the slot, `set` could write the viewed cell, and
for `n == 1` `get` returns 7 where the claim says 42.

```c filename=a_returned_guarded_borrow_needs_its_condition_decided.c
void wrap(int *z, int *q, int n) {}

int get(int *z, int *q, int n) {
    return *q;
}

void set(int *q) {
    *q = 7;
}

int run(int *z, int *q, int n) {
    *z = 0;
    *q = 42;
    wrap(z, q, n);
    set(q);
    if (n != 0) {
        return get(z, q, n);
    }
    return 42;
}
```

```click
resource answer(q: int32*) {
    owns *q;
    fact *q == 42;
}

resource slot(z: int32*, q: int32*, n: int32) {
    if n != 0 {
        owns *z;
        views answer(q);
    }
}

verifying "a_returned_guarded_borrow_needs_its_condition_decided.c";

void wrap(int32* z, int32* q, int32 n) {
    consumes *z;
    views answer(q);
    produces slot(z, q, n);
} by {
    if n != 0 {
        fold(slot(z, q, n));
        step_until(function.exit);
        close();
    } else {
        fold(slot(z, q, n));
        step_until(function.exit);
        close();
    }
}

int32 get(int32* z, int32* q, int32 n) {
    requires n != 0;
    consumes slot(z, q, n);
    ensures result == 42;
} by {
    unfold(slot(z, q, n));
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

int32 run(int32* z, int32* q, int32 n) {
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
    branch {
        true => {
            step();
            step();
            close();
        }
        false => { }
    }
    step();
    close();
}
```

```expect
fail: its `views` are under an `if` whose condition is not known at this call
```
