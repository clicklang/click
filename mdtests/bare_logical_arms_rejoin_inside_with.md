# Logical arms rejoin inside a resource scope

The two arms write the same value through the opened resource. Their
shared continuation runs inside the scope, before the resource is restored.

```c filename=scoped_logical_join.c
int by_if(int *p, int flag) {
    *p = 1;
    return 2;
}
int by_cases(int *p, int flag) {
    *p = 1;
    return 2;
}
int by_match(int *p, int *q) {
    *p = 1;
    return 2;
}
```

```click
verifying "scoped_logical_join.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}
spec enum Choice { First, Second }
resource choice(q: int32*) {
    field model: Choice;
    owns q[0..1];
}

int32 by_if(int32* p, int32 flag) {
    owns r: slot(p);
    ensures result == 2;
} by {
    with(r) {
        if flag == 0 { step(); } else { step(); }
        have p[0] == 1;
    }
    step();
    close();
}

int32 by_cases(int32* p, int32 flag) {
    requires flag == 0 or flag == 1;
    owns r: slot(p);
    ensures result == 2;
} by {
    with(r) {
        cases {
            flag == 0 => { step(); },
            flag == 1 => { step(); },
        }
        have p[0] == 1;
    }
    step();
    close();
}

int32 by_match(int32* p, int32* q) {
    owns r: slot(p);
    owns c: choice(q);
    ensures result == 2;
} by {
    with(r) {
        match c.model {
            Choice::First => { step(); },
            Choice::Second => { step(); },
        }
        have p[0] == 1;
    }
    step();
    close();
}
```

```expect
pass
```
