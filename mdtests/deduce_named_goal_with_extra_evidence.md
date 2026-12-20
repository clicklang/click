# A named goal accepts available extra evidence in either order

```click
predicate positive(x: int32) { x > 0 }

theorem available(x: int32, y: int32) {
    requires positive(x);
    requires positive(y);
    ensures positive(x) by {
        have h: positive(x);
        deduce(h, positive(y));
    }
    ensures positive(y) by {
        have h: positive(y);
        deduce(positive(x), h);
    }
}
```

```expect
pass
```
