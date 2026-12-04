# `viewable_star` joins two views before a containment restricts them

`separation::viewable_star` gives viewability of a separating conjunction from
viewability of each part. It asserts no disjointness. With
`separation::contains_joined_ranges` and `separation::viewable_restrict`, it
joins adjacent symbolic ranges without search.

```click
import click::separation;

theorem joined(p: int32[], lo: int32, mid: int32, hi: int32) {
    requires lo <= mid;
    requires mid <= hi;
    requires viewable(p[lo..mid]);
    requires viewable(p[mid..hi]);
    ensures viewable(p[lo..hi]) by {
        have viewable(memory(p[lo..mid]) * memory(p[mid..hi])) by {
            apply(separation::viewable_star(memory(p[lo..mid]), memory(p[mid..hi])));
        }
        have contains(memory(p[lo..mid]) * memory(p[mid..hi]), memory(p[lo..hi])) by {
            apply(separation::contains_joined_ranges(p, lo, mid, hi));
        }
        apply(separation::viewable_restrict(memory(p[lo..mid]) * memory(p[mid..hi]), memory(p[lo..hi])));
    }
}
```

```expect
pass
```
