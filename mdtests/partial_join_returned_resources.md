# A nested finish shares the held resources at return

A split after return checks the held resource before proving the remaining
postcondition. The private arm and the continuation can each use the model.
The proof needs no preliminary `close()` to change the focused goal.

```c filename=returned.c
int by_if(int n, int *p) { return 0; }
int by_cases(int n, int *p) { return 0; }
int by_match(int n, int *p) { return 0; }
```

```click
verifying "returned.c";

spec enum Choice { First, Second, Third }
resource choice(p: int32*) {
    field model: Choice;
    owns p[0..1];
}

int32 by_if(int32 n, int32* p) {
    owns c: choice(p);
    ensures result == 0;
} by {
    step();
    if n >= 0 {
        if n == 1 { finish(); close(); } else {}
    } else {}
    have c.model == c.model;
    close();
}

int32 by_cases(int32 n, int32* p) {
    owns c: choice(p);
    ensures result == 0;
} by {
    step();
    cases {
        n >= 0 => { if n == 1 { finish(); close(); } else {} }
        n < 0 => {}
    }
    have c.model == c.model;
    close();
}

int32 by_match(int32 n, int32* p) {
    owns c: choice(p);
    ensures result == 0;
} by {
    step();
    match c.model {
        Choice::First => {},
        Choice::Second => {
            if n == 1 { finish(); close(); } else {}
        },
        Choice::Third => {},
    }
    have c.model == c.model;
    close();
}
```

```expect
pass
```
