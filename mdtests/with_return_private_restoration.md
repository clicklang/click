# Finishing a returned arm still checks resource restoration

```c filename=with_undecided_match.c
int32 read_tag(int32 x) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }

int32 read_tag(int32 x) {
    requires x == 1 or x == 2;
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        if x == 1 { unfold(r.child); finish(); } else { }
    }
}
```

```expect
fail: fold requires an owned, folded child
```
