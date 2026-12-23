# A `break` from a `switch` keeps the locals that are still in scope

A statement follows the first `switch` in the loop body, so its `break` stays
inside the body and `x` is still alive. The second `switch` ends the body, and
its `break` leaves only `x` behind: `r` outlives the loop.

```c filename=live_break.c
int f(int n) {
    int r = 0;
    int *p = &r;
    for (int i = 0; i < 1; i++) {
        int x = 7;
        switch (n) {
        case 1:
            p = &x;
            break;
        default:
            r = 0;
        }
        r = *p;
        switch (n) {
        case 1:
            p = &r;
            break;
        default:
            r = 0;
        }
    }
    return *p;
}
```

```click
verifying "live_break.c";

int32 f(int32 n) {
    requires n == 1;
    ensures result == 7;
}
```

```expect
pass
```
