# Tactics after `outcomes` in a branch arm name the shared continuation

The C `if` has no `else`, and its then arm calls a function that may throw.
The proof `if` at that C `if` is checked as one `branch`, so each arm stops at
the shared continuation after the C `if`. Here a `step()` follows `outcomes`
inside the then arm, past where the returned outcome ends. The refusal must
say that the shared continuation goes after the proof `if`, not report an
internal error that no driver accepts the shape.

```c filename=forks.c
int32 helper(int32 x) { return x; }
int32 inside(int32 x) {
    int32 y = 0;
    if (x > 0) {
        y = helper(x);
    }
    return y;
}
```

```click
verifying "forks.c";

int32 helper(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int32 inside(int32 x) throws int32 {
    ensures result >= 0 by { step(); };
    exceptional ensures exception == 7 by {
        step();
        step();
        if at(region(2).entry, x) > at(region(2).entry, 0) {
            step();
            outcomes {
                returned => {
                }
                threw => {
                    have exception == 7 by {
                        close();
                    }
                    close();
                }
            }
            step();
        } else {
            step();
            step();
            step();
        }
    }
}
```

```expect
fail: this tactic after `outcomes` runs past the end of its `branch` arm
```
