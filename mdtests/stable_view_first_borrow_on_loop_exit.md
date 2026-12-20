# A temporary view on one loop exit returns the caller's ownership

Only one branch lends the cell to a reader. Both exits must leave the same
authority and let the caller write the cell after the loop.

```c filename=update.c
int inspect(int *p) { return *p; }

void update(int *p, int flag) {
    while (1) {
        if (flag) {
            inspect(p);
            break;
        }
        break;
    }
    *p = 7;
}
```

```click
verifying "update.c";

int32 inspect(int32 *p) {
    views p[0..1];
    ensures result == p[0];
}

void update(int32 *p, int32 flag) {
    owns p[0..1];
    ensures p[0] == 7;
} by {
    loop {
        owns p[0..1];
        decreases 0;
        initialize by close();
        maintain by {
            if flag == 0 {
                step(); step();
            } else {
                step(); step(inspect); step();
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
