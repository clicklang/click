# The inner range alone cannot justify an unconditional instance

```click
predicate related(i: int32, j: int32) { i == j }
theorem bad(n: int32, a: int32, b: int32) {
    requires (0..n).all(|i| { (i..n).all(|j| { related(i, j) }) });
    requires a <= b and b < n;
    ensures related(a, b) by {
        instantiate((0..n).all(|i| { (i..n).all(|j| { related(i, j) }) }), a, b);
        deduce(related(a, b));
    }
}
```

```expect
fail: premise 0 is not exactly available
```
