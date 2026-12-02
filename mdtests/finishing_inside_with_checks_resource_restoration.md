# A finishing arm still restores its enclosing resource

The continuing arm establishes the interface. Both paths finish execution
inside the resource scope, which restores the instance on each path.

```c filename=finish_inside_scope.c
int pick(int *p, int flag) {
    if (flag == 0) { return 7; }
    return 5;
}
int pick_cases(int *p, int flag) {
    return 5;
}
int pick_match(int *p, int *q, int flag) {
    return 5;
}
```

```click
verifying "finish_inside_scope.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 pick(int32* p, int32 flag) {
    owns r: slot(p);
    ensures result == 5 or result == 7;
} by {
    with(r) {
        if flag == 0 ensuring { fact flag != 0; } then {
            finish();
            step();
            step();
        } else {
            step();
        }
        have flag != 0 by close();
        step();
        step();
    }
    close();
}

int32 pick_cases(int32* p, int32 flag) {
    requires flag == 0 or flag == 1;
    owns r: slot(p);
    ensures result == 5;
} by {
    with(r) {
        cases ensuring { fact flag == 1; } {
            flag == 0 => { finish(); step(); },
            flag == 1 => {},
        }
        have flag == 1 by close();
        step();
    }
    close();
}

spec enum Choice { First, Second, Third }
resource choice(q: int32*) {
    field model: Choice;
    owns q[0..1];
}

int32 pick_match(int32* p, int32* q, int32 flag) {
    requires flag >= 0;
    owns r: slot(p);
    owns c: choice(q);
    ensures result == 5;
} by {
    with(r) {
        match c.model ensuring { fact flag >= 0; } {
            Choice::First => { finish(); step(); },
            Choice::Second => {},
            Choice::Third => {},
        }
        have flag >= 0 by close();
        step();
    }
    close();
}
```

```expect
pass
```
