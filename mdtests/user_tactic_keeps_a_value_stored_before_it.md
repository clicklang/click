# A value stored before a user-defined tactic is still known after it

`divide` runs no program code, so the value `write_then_read` stores in `p->b`
stands once the tactic has moved `p->b` into another resource.

```c filename=user_tactic_keeps_a_value_stored_before_it.c
struct pr { int32 a; int32 b; };

int32 write_then_read(struct pr *p) {
    p->b = 5;
    p->a = 1;
    return p->b;
}
```

```click
verifying "user_tactic_keeps_a_value_stored_before_it.c";

resource both(p: struct pr*) {
    owns p->a;
    owns p->b;
}

resource first(p: struct pr*) {
    owns p->a;
}

resource second(p: struct pr*) {
    owns p->b;
}

tactic divide(p: struct pr*) {
    consumes both(p);
    produces first(p);
    produces second(p);
} by {
    unfold(both(p));
    fold(first(p));
    fold(second(p));
}

int32 write_then_read(struct pr* p) {
    consumes p->a;
    consumes p->b;
    produces first(p);
    produces second(p);
    ensures result == 5;
} by {
    step();
    step();
    fold(both(p));
    divide(p);
    unfold(second(p));
    step();
    fold(second(p));
    close();
}
```

```expect
pass
```
