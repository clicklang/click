# A loop keeps what a store after a nested block wrote

The store after the nested block writes the global `g`, not the ended local of
the same name, so the global is 5 after any pass.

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
    ensures result == 5;
} by {
    step();
    step();
    loop {
        owns g;
        invariant i == 0 or g == 5;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
