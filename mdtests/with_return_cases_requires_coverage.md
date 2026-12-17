# Return cases must prove coverage before using either assumption

```c filename=with_undecided_match.c
int32 read_tag(int32 x) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }

int32 read_tag(int32 x) {
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        cases {
            x == 1 => { unfold(r.child); fold(r.child); }
            x == 2 => {}
        }
        have result == 7;
    }
}
```

```expect
fail: `cases` could not prove that its alternatives are exhaustive: `x == 1 or x == 2`
```
