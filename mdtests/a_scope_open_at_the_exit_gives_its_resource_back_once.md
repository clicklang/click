# A scope open at the exit gives its resource back once

Each scope is still open when the function returns, so the exit hands the
resources to the caller only after the scopes have folded them. The first
function opens its scope after a step, the second closes its claims inside
the scope, and the third has two scopes open.

```c filename=t.c
void nop(void);
void late(int *p, int x) { nop(); p[0] = x; }
void inside(int *p, int x) { p[0] = x; }
void nested(int *p, int x) { p[0] = x; }
```

```click
verifying "t.c";

resource cell(p: int32*) { owns p[0..1]; fact p[0] > 0 or p[0] < -1; }
resource two(p: int32*) { owns cell(p); owns p[1..2]; }

extern void nop() { ensures 0 == 0; }

void late(int32* p, int32 x) {
    requires x > 0;
    owns cell(p);
} by {
    step();
    with (cell(p)) {
        step_until(function.exit);
        have p[0] > 0 or p[0] < -1 by { close(); }
    }
    close();
}

void inside(int32* p, int32 x) {
    requires x > 0;
    owns cell(p);
} by {
    with (cell(p)) {
        step_until(function.exit);
        have p[0] > 0 or p[0] < -1 by { close(); }
        close();
    }
}

void nested(int32* p, int32 x) {
    requires x > 0;
    owns two(p);
} by {
    with (two(p)) {
        with (cell(p)) {
            step_until(function.exit);
            have p[0] > 0 or p[0] < -1 by { close(); }
        }
        have x > 0 by { close(); }
    }
    close();
}
```

```expect
pass
```
