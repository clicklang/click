# Continuing after a terminal match requires an interface

The proof writes a shared `step()` after a bare match. A bare match requires
each constructor arm to finish the proof, so the checker points to the match
and asks for an interface or for the suffix to be written in the arms.

```c filename=proof_match_arms_must_rejoin.c
struct cell { int32 value; };

int32 peek(struct cell *node) {
    int32 a;
    a = 0;
    return a;
}
```

```click
verifying "proof_match_arms_must_rejoin.c";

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
    ensures result == 0;
} by {
    step();
    match c.model {
        Sign::Neg(value) => {
            unfold(c);
        },
        Sign::Pos(value) => {
            have value < 0 or value >= 0;
        },
    }
    step();
    step();
    close();
}
```

```expect
fail: a proof `match` without `ensuring` finishes its proof in each arm
```
