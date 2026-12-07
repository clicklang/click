# A named range-fold append keeps the initializer fixed

Changing a call's endpoint would change this fold's initializer as well. The
ordinary raw append law still uses one initializer for both sides.

```click
function seeded(hi: int32) -> Integer {
    (0..hi).fold(to_integer(hi), |acc, k| { acc + to_integer(k) })
}

theorem reject_changed_seed() {
    ensures seeded(1) == seeded(0) by {
        apply(integer_range_fold_append(seeded(0)));
        close();
    }
}
```

```expect
fail: the fold's initial value also reads endpoint parameter
```
