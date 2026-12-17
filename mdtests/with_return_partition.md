# A mixed partition leaves the outside continuation to the joined live paths

An early return restores the instance privately. Each surviving group can
use the same instance again after leaving the scope.

```c filename=scoped_partition.c
int by_cases(int *p, int x) { return x; }
int by_match(int *p, int *q, int x) { return x; }
int by_switch(int *p, int tag) {
    int value = 2;
    switch (tag) {
    case 0: value = 3; break;
    case 1: return 7;
    default: value = 4;
    }
    return value;
}
```

```click
verifying "scoped_partition.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 by_cases(int32* p, int32 x) {
    requires x == 0 or x == 1 or x == 2;
    owns r: slot(p);
    ensures result == x;
} by {
    with(r) {
        cases ensuring { fact x == 0; } {
            x == 0 => {}
            x == 1 => { step(); }
            x == 2 => { step(); }
        }
        have x == 0 by close();
    }
    with(r) { have x == 0 by close(); }
    step();
}

spec enum Choice { First, Second, Third }
resource choice(q: int32*) {
    field model: Choice;
    owns q[0..1];
}

int32 by_match(int32* p, int32* q, int32 x) {
    requires x >= 0;
    owns r: slot(p);
    owns c: choice(q);
    ensures result == x;
} by {
    with(r) {
        match c.model ensuring { fact x >= 0; } {
            Choice::First => { step(); },
            Choice::Second => {},
            Choice::Third => {},
        }
        have x >= 0 by close();
    }
    with(r) { have x >= 0 by close(); }
    step();
}

int32 by_switch(int32* p, int32 tag) {
    owns r: slot(p);
    ensures result >= 2;
} by {
    step_until(statement(1).entry);
    with(r) {
        branch ensuring { fact value >= 2; } {
            0 => { step_until(statement(2).entry); }
            1 => { step(); close(); }
            default => { step_until(statement(2).entry); }
        }
        have value >= 2 by close();
    }
    with(r) { have value >= 2 by close(); }
    step();
    close();
}
```

```expect
pass
```
