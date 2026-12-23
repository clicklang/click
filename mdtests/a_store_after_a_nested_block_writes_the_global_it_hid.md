# A store after a nested block writes the global the block hid

Each pass sets the global `g` to 5, after the block whose own `g` is 5 has
ended. The invariant `g == 1` does not hold after the first pass, and the
function returns 5.

```c filename=hidden_global.c
int g = 1;

int f(void) {
    int i = 0;
    while (i < 2) {
        int h = g;
        {
            int g = 5;
            h = g;
        }
        g = h;
        i = i + 1;
    }
    return g;
}
```

```click
verifying "hidden_global.c";

int32 f() {
    owns g;
    requires g == 1;
    ensures result == 1;
} by {
    step();
    step();
    loop {
        owns g;
        invariant g == 1;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `g == 1` remained open
```
