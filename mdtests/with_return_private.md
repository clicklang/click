# A post-return split inside with can finish one arm privately

The finishing arm owes the contract and restores the open resource. Only
the other arm has to establish the fact used after the split.

```c filename=private.c
int by_if(int x) { return x; }
int by_cases(int x) { return x; }
int by_match(void) { return 7; }
int nested(int x) { return 7; }
```

```click
verifying "private.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }

int32 by_if(int32 x) {
    owns r: outer();
    ensures result == x;
} by {
    step_until(function.exit);
    with(r) {
        if x == 1 {
            unfold(r.child);
            fold(r.child);
            finish();
        } else {}
        have x != 1;
    }
}

int32 by_cases(int32 x) {
    requires x == 1 or x == 2;
    owns r: outer();
    ensures result == x;
} by {
    step_until(function.exit);
    with(r) {
        cases ensuring { fact x == 2; } {
            x == 1 => { finish(); }
            x == 2 => {}
        }
        have x == 2;
    }
}

int32 by_match() {
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        match r.child.model {
            Model::Here => { finish(); },
            Model::Missing => {},
        }
        have r.child.model == Model::Missing;
    }
}

int32 nested(int32 x) {
    requires x == 1 or x == 2;
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        if x == 1 {
            if x > 0 { finish(); } else {}
        } else {}
        have x == 2;
    }
}
```

```expect
pass
```
