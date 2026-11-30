# A proof `if` before the first statement rejoins

The arms check the `ensuring` interface at the bound entry state. The
continuation runs once from the joined state, including inside `with`.

```c filename=a_proof_if_before_the_first_statement_rejoins.c
int32 f(int32 x) {
    if (x > 0) {
        return 1;
    }
    return 0;
}

struct cell { int32 value; };

int32 peek(struct cell* p, int32 x) {
    return p->value;
}
```

```click
verifying "a_proof_if_before_the_first_statement_rejoins.c";

int32 f(int32 x) {
    requires x == 1 or x == 2;
    ensures result == 1;
} by {
    if x == 1 ensuring { fact x > 0; } then {
        have x > 0;
    } else {
        have x > 0;
    }
}

resource slot(p: struct cell*) {
    field model: int32;
    owns p->value;
    fact p->value == model;
}

int32 peek(struct cell* p, int32 x) {
    requires p != 0;
    owns c: slot(p);
    ensures result == old(c.model);
} by {
    with(c) {
        if x == 0 ensuring {} then {
        } else {
        }
        step();
    }
    close();
}
```

```expect
pass
```
