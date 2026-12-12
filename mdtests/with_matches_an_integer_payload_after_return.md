# A decided match in a returned scope binds an Integer field

```c filename=with_undecided_match.c
int32 read_tag(void) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here(Integer), Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }

int32 read_tag() {
    owns r: outer();
    requires r.child.model == Model::Here(7);
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        match r.child.model {
            Model::Here(n) => { unfold(r.child); fold(r.child); have n == 7 by close(); },
            Model::Missing => {},
        }
    }
}
```

```expect
pass
```
