# Match a decided model in a resource scope opened at return

The scope exposes the named child and observes its model before the match.
The surviving arm can unfold and refold the child and check its interface.

```c filename=with_decided_match.c
int32 read_tag(void) { return 7; }
int32 nested(int32 x) { return 7; }
```

```click
verifying "with_decided_match.c";

spec enum Model { Here(int32), Missing }
resource leaf() {
    field model: Model;
    fact model == Model::Here(7);
}
resource outer() { owns child: leaf(); }

int32 read_tag() {
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        observe(r.child);
        match r.child.model ensuring { fact result == 7; } {
            Model::Missing => { close(); },
            Model::Here(value) => {
                unfold(r.child);
                fold(r.child);
                have value == 7 by close();
            },
        }
        have r.child.model == Model::Here(7) by close();
    }
    close();
}

int32 nested(int32 x) {
    owns r: outer();
    ensures result == 7;
} by {
    step();
    if x == 0 {
        with(r) {
            observe(r.child);
            match r.child.model ensuring { fact result == 7; } {
                Model::Missing => { close(); },
                Model::Here(value) => {
                    unfold(r.child);
                    fold(r.child);
                    have value == 7 by close();
                },
            }
            have r.child.model == Model::Here(7) by close();
        }
    } else {
        finish();
        close();
    }
    close();
}
```

```expect
pass
```
