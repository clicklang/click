# A returned scope rejoins match arms that restore their resources

```c filename=with_undecided_match.c
int32 read_tag(void) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }
function id(x: int32) -> int32 { x }

int32 read_tag() {
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        match r.child.model {
            Model::Here => {
                unfold(r.child);
                fold(r.child);
                have id(7) == 7 by { reveal(id(7)); close(); }
            },
            Model::Missing => {
                have id(7) == 7 by { reveal(id(7)); close(); }
            },
        }
        have id(7) == 7 by close();
    }
}
```

```expect
pass
```
