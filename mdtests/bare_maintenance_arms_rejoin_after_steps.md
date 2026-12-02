# Bare maintenance arms rejoin after checked steps

The arms execute the first assignment. Their shared continuation executes
the decrement and reaches the loop back edge.

```c filename=maintain_join_steps.c
int by_if(int n, int flag) {
    while (n > 0) { n = n; n--; }
    return n;
}
int by_cases(int n, int flag) {
    while (n > 0) { n = n; n--; }
    return n;
}
int by_match(int n, int *p) {
    while (n > 0) { n = n; n--; }
    return n;
}
```
```click
verifying "maintain_join_steps.c";

int32 by_if(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            if flag == 0 { step(); } else { step(); }
            step();
        }
    }
    step();
    close();
}

int32 by_cases(int32 n, int32 flag) {
    requires n >= 0;
    requires flag == 0 or flag == 1;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        invariant flag == 0 or flag == 1;
        decreases n;
        maintain by {
            cases {
                flag == 0 => { step(); },
                flag == 1 => { step(); },
            }
            step();
        }
    }
    step();
    close();
}

spec enum Choice { First, Second }
resource cell(p: int32*) {
    field model: Choice;
    owns p[0..1];
}

int32 by_match(int32 n, int32* p) {
    requires n >= 0;
    owns c: cell(p);
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        owns c: cell(p);
        decreases n;
        maintain by {
            match c.model {
                Choice::First => { step(); },
                Choice::Second => { step(); },
            }
            step();
        }
    }
    step();
    close();
}
```
```expect
pass
```
