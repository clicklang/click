# One order step can connect the cited facts or goal to a library theorem

```click
predicate small(x: int32) { x <= 10 }
predicate tiny(x: int32) { x <= 7 }

theorem bounded(x: int32) {
    requires x <= 10;
    ensures small(x) by { reveal(small(x)); close(); }
}

theorem from_bounds(x: int32, y: int32, z: int32, k: int32) {
    requires x < 10;
    requires y <= 7;
    requires z <= k;
    requires k <= 10;
    ensures small(x) by { deduce(x < 10); }
    ensures small(y) by { deduce(y <= 7); }
    ensures small(z) by { deduce(k <= 10, z <= k); }
}

theorem upper(x: int32) {
    requires tiny(x);
    ensures x <= 10 by { reveal(tiny(x)); close(); }
}

theorem to_weaker(x: int32) {
    requires tiny(x);
    ensures x <= 11 by { deduce(tiny(x)); }
}
```

```expect
pass
```
