# A machine-valued fold's step is owed where its range runs

A condition that does not mention the item is owed only where the range has
one, so it follows from a divisor known nonzero, from an empty range, and
gives the divisor back where the range is known to run.

```click
theorem nonzero(h: int32, x: int32) {
    requires x > 0;
    ensures defined((0..h).fold((0 : int32), |a, k| { 1 / x }));
}

theorem empty(h: int32, x: int32) {
    requires h == 0;
    ensures defined((0..h).fold((0 : int32), |a, k| { 1 / x }));
}

theorem runs(h: int32, x: int32) {
    requires 0 < h;
    requires defined((0..h).fold((0 : int32), |a, k| { 1 / x }));
    ensures x != 0;
}
```

```expect
pass
```
