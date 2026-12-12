# A maintenance match keeps only what every arm establishes

The `Pos` arm establishes that the cell's entry model is not `Sign::Neg(-1)`;
the `Neg` arm does not, since its payload may be `-1`. After the arms rejoin,
the shared continuation cannot use the `Pos` arm's fact.

```c filename=loop_body_proof_match_keeps_only_common_facts.c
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
verifying "loop_body_proof_match_keeps_only_common_facts.c";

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
                    have old(c.model) != Sign::Neg(-1);
                },
            }
            have old(c.model) != Sign::Neg(-1);
        }
    }
    step();
    close();
}
```

```expect
fail: could not establish `old(c.model) != Sign::Neg(-1)`
```
