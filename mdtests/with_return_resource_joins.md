# A returned scope rejoins logical arms that restore their resources

```c filename=with_undecided_match.c
int32 read_tag(int32 x) { return 7; }
int32 cross_exit(int32 x) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }
predicate shared() { true }
theorem establish() { ensures shared() by { reveal(shared()); close(); } }

int32 read_tag(int32 x) {
    requires x == 2 or x == 1;
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        if x == 1 {
            unfold(r.child);
            apply(establish());
            fold(r.child);
        } else {
            apply(establish());
        }
        have shared() by close();
        cases ensuring { fact x > 0; } {
            x == 1 => { unfold(r.child); fold(r.child); have x > 0; }
            x == 2 => { have x > 0; }
        }
        have x > 0 by close();
        match r.child.model ensuring { fact shared(); } {
            Model::Here => { observe(r.child); unfold(r.child); fold(r.child); },
            Model::Missing => { apply(establish()); },
        }
        have result == 7;
    }
}

int32 cross_exit(int32 x) {
    requires x == 2 or x == 1;
    owns r: outer();
    ensures result == 7;
} by {
    with(r) {
        step();
        if x == 1 {
            apply(establish());
        } else {
            apply(establish());
        }
        have shared() by close();
        cases ensuring { fact x > 0; } {
            x == 1 => { unfold(r.child); fold(r.child); have x > 0; }
            x == 2 => { have x > 0; }
        }
        match r.child.model {
            Model::Here => { unfold(r.child); fold(r.child); },
            Model::Missing => { observe(r.child); },
        }
        have x > 0 by close();
    }
}
```

```expect
pass
```
