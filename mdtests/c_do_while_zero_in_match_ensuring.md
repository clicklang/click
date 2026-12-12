# A `do { ... } while (0)` statement inside `match ... ensuring`

Linux's `WRITE_ONCE` and similar kernel macros expand to nested
`do { ... } while (0)` statements. When a proof splits on a model with
`match ... ensuring` and steps through a `do { ... } while (0)` in each arm
before joining, the case-join evidence checker must track the entered loop's
exit continuation so `LoopTestFalse` exits the `do { ... } while (0)` back to
the enclosing statement sequence rather than rejecting the arm trace.

```c filename=do_while_join.c
struct cell {
    int32 value;
};

#define WRITE_ONCE_LIKE(x, val)                         \
    do {                                                \
        do {                                            \
            if (!(sizeof(x) == sizeof(int32))) {        \
            }                                           \
        } while (0);                                    \
        do {                                            \
            (x) = (val);                                \
        } while (0);                                    \
    } while (0)

int32 write_branched(struct cell *p, int32 flag) {
    int32 out = 0;
    if (flag) {
        WRITE_ONCE_LIKE(p->value, 7);
        out = 1;
    } else {
        WRITE_ONCE_LIKE(p->value, 7);
        out = 1;
    }
    return out;
}
```

```click
verifying "do_while_join.c";

spec enum Choice {
    Zero,
    One,
}

function choice_flag(c: Choice) -> int32 {
    match c {
        Choice::Zero => 0,
        Choice::One => 1,
    }
}

resource flag_choice(flag: int32) {
    field choice: Choice;
    fact flag == choice_flag(choice);
}

int32 write_branched(struct cell* p, int32 flag) {
    owns p->value;
    owns fc: flag_choice(flag);
    ensures fc.choice == old(fc.choice);
    ensures p->value == 7;
    ensures result == 1;
} by {
    step();
    step();
    match fc.choice ensuring {
        owns p->value;
        owns fc: flag_choice(flag);
        fact fc.choice == old(fc.choice);
        fact p->value == 7;
        fact out == 1;
    } {
        Choice::Zero => {
            unfold(fc);
            reveal(choice_flag(Choice::Zero));
            have flag == 0 by {
                rewrite(flag, choice_flag(old(fc.choice)));
                rewrite(old(fc.choice), Choice::Zero);
                rewrite(choice_flag(Choice::Zero), 0);
                close();
            }
            let fc = fold(flag_choice(flag), { choice: Choice::Zero });
            step();
            step(); step(); step(); step(); step(); step(); step(); step(); step();
            step();
            have fc.choice == old(fc.choice) by close();
        },
        Choice::One => {
            unfold(fc);
            reveal(choice_flag(Choice::One));
            have flag == 1 by {
                rewrite(flag, choice_flag(old(fc.choice)));
                rewrite(old(fc.choice), Choice::One);
                rewrite(choice_flag(Choice::One), 1);
                close();
            }
            let fc = fold(flag_choice(flag), { choice: Choice::One });
            step();
            step(); step(); step(); step(); step(); step(); step(); step(); step();
            step();
            have fc.choice == old(fc.choice) by close();
        },
    }
    step();
    close();
}
```

```expect
pass
```
