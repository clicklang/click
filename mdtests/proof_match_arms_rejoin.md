# An empty match interface rejoins a constructor-dependent resource proof

Each arm opens the cell under its constructor, steps the load, and restores
the cell. Opening requires the constructor. The empty interface rejoins the
arms without exporting facts about either constructor.

```c filename=proof_match_arms_rejoin.c
struct cell { int32 value; };

int32 peek(struct cell *node) {
    int32 a;
    a = node->value;
    return a;
}
```

```click
verifying "proof_match_arms_rejoin.c";

spec enum Sign { Neg(int32), Pos(int32) }

resource cell(p: struct cell*) {
    field model: Sign;
    match model {
        Sign::Neg(value) => {
            owns p->value;
            fact p->value == value;
            fact value < 0;
        },
        Sign::Pos(value) => {
            owns p->value;
            fact p->value == value;
            fact value >= 0;
        },
    }
}

int32 peek(struct cell* node) {
    requires node != 0;
    owns c: cell(node);
    ensures result == node->value;
} by {
    step();
    match c.model ensuring {} {
        Sign::Neg(value) => {
            with(c) { step(); }
        },
        Sign::Pos(value) => {
            with(c) { step(); }
        },
    }
    step();
    close();
}
```

```expect
pass
```
