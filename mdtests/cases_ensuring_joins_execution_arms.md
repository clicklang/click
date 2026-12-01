# Explicit cases rejoin after different execution paths

The arms use their own assumptions to step the C condition and execute its
selected assignment. All three establish the interface and the proof runs
the return once from the joined state. A second proof joins its cases
after reaching function exit.

```c filename=cases_ensuring.c
int32 assign(int32 x) {
    int32 y;
    if (x == 0) {
        y = 4;
    } else {
        y = 7;
    }
    return y;
}

int32 assign_returned(int32 x) {
    return x;
}
```

```click
verifying "cases_ensuring.c";

int32 assign(int32 x) {
    requires x == 0 or x == 1 or x == 2;
    ensures 0 <= result;
} by {
    step();
    cases ensuring {
        fact 0 <= y;
    } {
        x == 0 => {
            step();
            step();
            have 0 <= y by close();
        }
        x == 1 => {
            step();
            step();
            have 0 <= y by close();
        }
        x == 2 => {
            step();
            step();
            have 0 <= y by close();
        }
    }
    step();
    close();
}

int32 assign_returned(int32 x) {
    requires x == 0 or x == 1 or x == 2;
    ensures 0 <= result;
} by {
    step_until(function.exit);
    cases ensuring { fact 0 <= result; } {
        x == 0 => { have 0 <= result by close(); }
        x == 1 => { have 0 <= result by close(); }
        x == 2 => { have 0 <= result by close(); }
    }
    close();
}
```

```expect
pass
```
