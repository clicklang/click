# Restoring a resource does not discharge a return interface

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
        if x == 1 ensuring { fact x == 1; } then { unfold(r.child); fold(r.child); } else { }
        have x == 1 or x == 2;
    }
}
```

```expect
fail: did not establish fact `x == 1`
```
