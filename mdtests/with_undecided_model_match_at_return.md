# An undecided model split identifies the unsupported match

```c filename=with_undecided_match.c
int32 read_tag(void) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }

int32 read_tag() {
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        match r.child.model {
            Model::Here => {},
            Model::Missing => {},
        }
    }
}
```

```expect
fail: a `match` that splits a return path cannot run inside a post-return `with`
```
