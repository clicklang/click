# An uncited upper bound cannot supply a transitivity step

```click
predicate small(x: int32) { x <= 10 }

theorem bounded(x: int32) {
    requires x <= 10;
    ensures small(x) by { reveal(small(x)); close(); }
}

theorem missing(x: int32, y: int32) {
    requires x <= y;
    requires y <= 10;
    ensures small(x) by { deduce(x <= y); }
}
```

```expect
fail: could not prove the current goal
```
