# Owning a resource establishes the bounds on its active quantities

The named instance stores a count in a model field. The ordinary batch takes
its count as a parameter. In `known`, the premise makes the subtraction safe
and the batch supplies the bound on its result. The last proof decides the
guard after entry.

```c filename=quantity.c
void keep(int *p) { }
void known(int *p, int n) { }
void conditional(int *p, int n, int active) { }
```

```click
verifying "quantity.c";
resource cell(p: int32*) { owns *p; }
resource bundle(p: int32*) {
    field amount: int32;
    owns amount of cell(p);
}
resource batch(p: int32*, n: int32, active: int32) {
    if active == 1 { owns n of cell(p); }
}

void keep(int32* p) {
    owns s: bundle(p);
    ensures s.amount == old(s.amount);
} by {
    have s.amount >= 0;
    let { amount: n } = unfold(s);
    have n >= 0;
    step_until(function.exit);
    let s = fold(bundle(p), { amount: n });
    close();
}

void known(int32* p, int32 n) {
    requires 0 <= n;
    owns batch(p, 1 - n, 1);
    ensures 0 <= 1 - n;
}

void conditional(int32* p, int32 n, int32 active) {
    owns batch(p, n, active);
    ensures active == 1 implies 0 <= n;
} by {
    if active == 1 {
        unfold(batch(p, n, active));
        have 0 <= n;
        step_until(function.exit);
        fold(batch(p, n, active));
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
