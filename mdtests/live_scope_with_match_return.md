# A match inside with can return from one constructor without finish()

```c filename=finish_inside_scope.c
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
            Choice::First => { step(); },
            Choice::Second => {},
            Choice::Third => {},
        }
        have flag >= 0 by close();
        step();
    }
}
```

```expect
pass
```
