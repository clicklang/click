# A theorem parameter cannot capture a free name in a lambda

```click
theorem fact(p: fn(int32) -> Prop, x: int32) {
    requires p(x);
    ensures p(x);
}
theorem test(x: int32) {
    ensures x == x by { apply(fact(|i: int32| -> Prop { i == x }, 0)); }
}
```

```expect
fail: has an unproved obligation
```
