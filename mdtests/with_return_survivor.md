# A return inside with leaves the outer continuation to the surviving arm

A return reached by stepping has the same effect on the continuation as
an explicit finish. The surviving path can open the restored instance
again and use the fact it kept from the split.

```c filename=scope_returns.c
int by_if(int *p, int x) { return x; }
int by_cases(int *p, int x) { return x; }
int by_branch(int *p, int x) {
    if (x == 0) { return 0; }
    return x;
}
```

```click
verifying "scope_returns.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 by_if(int32* p, int32 x) {
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        if x == 0 ensuring { fact x != 0; } then { step(); } else {}
    }
    with(r) { have x != 0 by close(); }
    step();
}

int32 by_cases(int32* p, int32 x) {
    requires x == 0 or x != 0;
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        cases {
            x == 0 => {}
            x != 0 => { step(); }
        }
        have x == 0 by close();
    }
    with(r) { have x == 0 by close(); }
    step();
}

int32 by_branch(int32* p, int32 x) {
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        branch {
            true => { step(); }
            false => {}
        }
    }
    with(r) { have x != 0 by close(); }
    step();
}
```

```expect
pass
```
