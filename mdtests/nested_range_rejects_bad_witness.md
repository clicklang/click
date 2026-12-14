# The inner witness needs its own lower bound

```click
theorem bad(n: int32) {
    requires 1 < n;
    ensures (0..n).any(|i| { (i..n).any(|j| { j == 0 }) }) by {
        witness(1, 0);
        close();
    }
}
```

```expect
fail: unproved witness range
```
