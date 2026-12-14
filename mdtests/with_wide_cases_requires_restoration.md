# A three-way split must restore the resource in the middle arm too

```c filename=with_undecided_match.c
int32 read_tag(int32 x) { return 7; }
```

```click
verifying "with_undecided_match.c";

spec enum Model { Here, Missing }
resource leaf() { field model: Model; }
resource outer() { owns child: leaf(); }

int32 read_tag(int32 x) {
    requires x == 1 or x == 2 or x == 3;
    owns r: outer();
    ensures result == 7;
} by {
    step_until(function.exit);
    with(r) {
        cases {
            x == 1 => {}
            x == 2 => { unfold(r.child); }
            x == 3 => {}
        }
    }
}
```

```expect
fail: return cases arm must restore its resource state before rejoining
```
