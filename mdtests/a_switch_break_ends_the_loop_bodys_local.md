# A `break` from a loop body's last `switch` ends the body's locals

The `switch` is the last statement of the loop body, so `break` leaves the
body too and `x` stops existing. Reading it through `p` is undefined
behaviour: the compiled function need not return 7.

```c filename=switch_break.c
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
    }
    return *p;
}
```

```click
verifying "switch_break.c";

int32 f(int32 n) {
    requires n == 1;
    ensures result == 7;
}
```

```expect
fail: invalid memory access
```
