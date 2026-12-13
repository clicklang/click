# Arms that step a decided pointer comparison rejoin

Each arm of the proof `if` opens the cell, steps the C `if (p == q)`, whose
guard is false because the proof holds both cells, steps the empty arm that
guard selects, and stores through `p`. The arms refold the cell with
different models, so they rejoin through `ensuring`.

The comparison uses the ownership available when the proof opens the
cells. Stepping the empty arm leaves the store as the next statement.
After the store, the join must reconcile the two memories even though
each arm discarded different cached values.

```c filename=proof_if_ensuring_arms_step_a_pointer_comparison.c
struct cell { int32 value; };

int32 pick(struct cell *p, struct cell *q, int32 x) {
    int32 a;
    a = 0;
    if (p == q) {
        a = 1;
    }
    p->value = a;
    return a;
}
```

```click
verifying "proof_if_ensuring_arms_step_a_pointer_comparison.c";

resource cell(p: struct cell*) {
    field model: int32;
    owns p->value;
    fact p->value == model;
}

int32 pick(struct cell* p, struct cell* q, int32 x) {
    requires p != 0;
    requires q != 0;
    owns c: cell(p);
    owns d: cell(q);
    ensures result == 0;
} by {
    step();
    step();
    unfold(d);
    if x <= 0 ensuring {
        owns c: cell(p);
        fact a == 0;
    } then {
        unfold(c);
        step();
        step();
        step();
        let c = fold(cell(p), { model: 0 });
    } else {
        unfold(c);
        step();
        step();
        step();
        let c = fold(cell(p), { model: p->value });
    }
    let d = fold(cell(q), { model: q->value });
    step();
    close();
}
```

```expect
pass
```
