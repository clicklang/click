# A return match rejects an arm that leaves a resource unfolded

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
            Model::Here => { unfold(r.child); },
            Model::Missing => {},
        }
    }
}
```

```expect
fail: return match arm must restore its resource state before rejoining
```
