# A loop holding an undecided arm keeps memory the function holds

The loop may write anywhere its resource might reach, but the function holds
`*q` itself across the loop, so `*q` keeps its value.

```c filename=a_loop_holding_an_undecided_arm_keeps_memory_the_function_holds.c
int f(int *y, int *q, int n) {
    int i;
    i = 0;
    *y = 2;
    while (i < 3) {
        *y = 9;
        i = i + 1;
    }
    return *y;
}
```

```click
spec enum Slot {
    Empty,
    Full(int32*),
}

resource box(a: int32) {
    field q: int32*;
    owns *q;
}

resource slot(a: int32) {
    field model: Slot;
    match model {
        Slot::Empty => { },
        Slot::Full(v) => {
            owns rest: box(a);
            fact rest.q == v;
        },
    }
}

tactic blur(n: int32) {
    owns s: slot(0);
    ensures n < 50 implies s.model == old(s.model);
} by {
    have n < 50 implies s.model == old(s.model) by { intro() { close(); } }
}

verifying "a_loop_holding_an_undecided_arm_keeps_memory_the_function_holds.c";

int32 f(int32* y, int32* q, int32 n) {
    consumes *y;
    owns *q;
    requires n + 1 < 51;
    requires n < 1000;
    requires separate(memory(*y), memory(*q));
    ensures *q == old(*q);
} by {
    step();
    step();
    step();
    have *y == 2 by close();
    let b = fold(box(0), { q: y });
    let s = fold(slot(0), { model: Slot::Full(y), rest: b });
    blur(n, { s: s });
    loop {
        owns s: slot(0);
        invariant 0 <= i and i <= 3;
        invariant n < 50 implies s.model == Slot::Full(y);
        decreases 3 - i;
        initialize by close();
        maintain by {
            have n < 50 by close();
            have s.model == Slot::Full(y) by close();
            let { rest: r } = unfold(s);
            let { q: m } = unfold(r);
            have m == y by close();
            step();
            step();
            let r = fold(box(0), { q: y });
            let s = fold(slot(0), { model: Slot::Full(y), rest: r });
            close();
        }
    }
    have n < 50 by close();
    have s.model == Slot::Full(y) by close();
    let { rest: r } = unfold(s);
    let { q: m } = unfold(r);
    have m == y by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
