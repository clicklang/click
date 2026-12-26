# A machine-valued fold's step that can overflow is not defined

`k + 5` overflows at the last items of a long range.

```click
theorem unbounded(n: int32) {
    ensures defined((0..n).fold((0 : int32), |a, k| { k + 5 }));
}
```

```expect
fail: could not establish `defined((0..n).fold((0 : int32), |a, k| { (k + 5) }))`
```
