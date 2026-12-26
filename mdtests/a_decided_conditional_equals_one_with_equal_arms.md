# A decided conditional equals one with equal arms

The left `if` selects `y`, converted to the type the arms join at, and both
arms of the right one are `y`. Once the selected arm is in place, the two
sides are conversions of `y` and of `if g == 1 { y } else { y }`, which are
equal at `y`'s own type. `close()` proves that equality first; it once
planned a step its own check refused.

```click
theorem decided_by_constant(y: int32, w: int64, g: int32) {
    ensures (if 1 == 1 { y } else { w }) == (if g == 1 { y } else { y });
    ensures (if g == 1 { y } else { y }) == (if 1 == 1 { y } else { w });
    ensures (if 1 == 1 { (y as int64) } else { w }) == (if g == 1 { y } else { y });
}

theorem decided_by_fact(y: int32, w: int64, g: int32, c: int32) {
    requires c == 1;
    ensures (if c == 1 { y } else { w }) == (if g == 1 { y } else { y });
}

theorem unsigned_types(y: uint32, w: uint64, x: uint32, z: int32, g: int32) {
    ensures (if 1 == 1 { y } else { w }) == (if g == 1 { y } else { y });
    ensures (if 1 == 1 { z } else { x }) == (if g == 1 { z } else { z });
}

theorem arms_equal_by_fact(y: int32, w: int64, z: int32, g: int32) {
    requires z == y;
    ensures (if 1 == 1 { y } else { w }) == (if g == 1 { y } else { z });
}
```

```expect
pass
```
