# A machine-valued fold that runs no step owes nothing of it

Whether `1 / x` divides by zero does not depend on the item, but the empty
range never evaluates it. Owing it without the range made `defined` of a fold
with variable bounds claim `x != 0`, and a constant empty range then proved
`0 == 1`.

```click
theorem c(h: int32, x: int32) {
    requires defined((0..h).fold((0 : int32), |a, k| { 1 / x }));
    ensures x != 0;
}

theorem no() {
    ensures 0 == 1 by { apply(c(0, 0)); close(); }
}
```

```expect
fail: could not establish `x != 0`
```
