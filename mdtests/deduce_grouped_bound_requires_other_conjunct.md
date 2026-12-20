# Adapting one bound still requires the other conjunct to be cited

```click
predicate inside(x: int32) { 0 <= x and x <= 10 }

theorem interval(x: int32) {
    requires 0 <= x and x <= 10;
    ensures inside(x) by { reveal(inside(x)); close(); }
}

theorem missing(x: int32) {
    requires 2 <= x;
    requires x <= 10;
    ensures inside(x) by { deduce(2 <= x); }
}
```

```expect
fail: could not prove the current goal
```
