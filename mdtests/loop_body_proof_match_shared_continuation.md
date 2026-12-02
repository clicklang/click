# A bare maintenance match checks its continuation

Both constructor arms reach the same program point and rejoin. The
continuation still owes its `i >= 0` fact, which the checked facts at this
join do not establish.

```c filename=loop_body_proof_match_shared_continuation.c
struct cell { int32 value; };

void spin(struct cell *node, int32 n) {
    int32 i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
}
```

```click
verifying "loop_body_proof_match_shared_continuation.c";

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

void spin(struct cell* node, int32 n) {
    requires n >= 0;
    requires node != 0;
    owns c: cell(node);
    ensures c.model == old(c.model);
} by {
    step();
    step();
    loop {
        decreases n - i;
        owns c: cell(node);
        invariant i >= 0;
        invariant i <= n;
        invariant c.model == old(c.model);

        initialize by close();
        maintain by {
            match c.model {
                Sign::Neg(value) => {
                    have Sign::Neg(value) == old(c.model) by {
                        close() using { c.model == Sign::Neg(value); c.model == old(c.model); };
                    }
                    unfold(c);
                    step();
                    let c = fold(cell(node), { model: Sign::Neg(value) });
                },
                Sign::Pos(value) => {
                    have Sign::Pos(value) == old(c.model) by {
                        close() using { c.model == Sign::Pos(value); c.model == old(c.model); };
                    }
                    unfold(c);
                    step();
                    let c = fold(cell(node), { model: Sign::Pos(value) });
                },
            }
            have i >= 0;
        }
    }
    step();
    close();
}
```

```expect
fail: could not establish `i >= 0`
```
