# A resource scope accepts three alternatives before and after return

Each split must restore the child and run its continuation once. The
second split changes resources only in the last arm, so the first two
arms alone would be a purely logical split.

```c filename=with_wide_cases.c
int32 read_tag(int32 x) { return 7; }
```

```click
verifying "with_wide_cases.c";

resource leaf() { field tag: int32; }
resource outer() { owns child: leaf(); }

int32 read_tag(int32 x) {
    owns r: outer();
    requires x == 1 or x == 2 or x == 3;
    ensures result == 7;
} by {
    with(r) {
        cases {
            x == 1 => { unfold(r.child); fold(r.child); }
            x == 2 => {}
            x == 3 => {}
        }
        unfold(r.child);
        fold(r.child);
    }
    step_until(function.exit);
    with(r) {
        cases {
            x == 1 => {}
            x == 2 => {}
            x == 3 => { unfold(r.child); fold(r.child); }
        }
        have result == 7;
    }
}
```

```expect
pass
```
