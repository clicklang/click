# A maintenance match checks its shared continuation

Both constructor arms reach the same program point and rejoin through an
explicit resource interface. The continuation keeps the facts every arm
establishes: each arm runs `i = i + 1` from the head of the pass, where
`i >= 0` and `i < n` hold, so `i >= 0` holds after the join. The proof cites
the head's `i` as `at(loop(0).head, i)`.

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
            match c.model ensuring {
                owns c: cell(node);
                fact c.model == old(c.model);
            } {
                Sign::Neg(value) => {
                    have Sign::Neg(value) == old(c.model) by {
                        deduce(c.model == Sign::Neg(value), c.model == old(c.model));
                    }
                    unfold(c);
                    step();
                    let c = fold(cell(node), { model: Sign::Neg(value) });
                },
                Sign::Pos(value) => {
                    have Sign::Pos(value) == old(c.model) by {
                        deduce(c.model == Sign::Pos(value), c.model == old(c.model));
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
pass
```
