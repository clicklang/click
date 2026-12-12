# `close()` joins two adjacent viewable ranges

Two viewable ranges on one base that meet at `p[2]` cover `p[0..4]`. The solve
planner writes the join through ordinary laws: `separation::viewable_star`
names both views, `separation::contains_joined_ranges` covers the whole range,
and `separation::viewable_restrict` narrows to it.

```click
theorem leaf(p: int32[]) {
    requires viewable(p[0..2]);
    requires viewable(p[2..4]);
    ensures viewable(p[0..4]) by { close(); }
}
```

```expect
pass
```
