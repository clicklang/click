# A match over an observed pointer binder raises

```c filename=same_cell.c
struct cell {
    int value;
};

int same_cell(struct cell* p, struct cell* target) {
    return p == target;
}
```

```click
verifying "same_cell.c";

spec enum Slot {
    Empty,
    Full(struct cell*, int),
}

resource slot_at(p: struct cell*) {
    field model: Slot;
    match model {
        Slot::Empty => { fact p == 0; },
        Slot::Full(identity, value) => {
            owns *p;
            fact p != 0;
            fact p == identity;
            fact p->value == value;
        },
    }
}

function holds(slot: Slot, target: struct cell*) -> Bool {
    match slot {
        Slot::Empty => false,
        Slot::Full(cell, value) => address(cell) == address(target),
    }
}

int same_cell(struct cell* p, struct cell* target) {
    owns s: slot_at(p);
    requires target != 0;
    requires p == target or address(p) != address(target);
    ensures s.model == old(s.model);
    ensures result == holds(old(s.model), target) as int32;
} by {
    match s.model {
        Slot::Empty => {
            unfold(s);
            step_until(function.exit);
            let s = fold(slot_at(p), { model: Slot::Empty });
            close();
        },
        Slot::Full(identity, value) => {
            unfold(s);
            step_until(function.exit);
            let s = fold(slot_at(p), { model: Slot::Full(identity, value) });
            close();
        },
    }
}
```

```expect
pass
```
