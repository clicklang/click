# Pure theorems quantify over functions

```click
theorem fold_empty(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires hi <= lo;
    ensures (lo..hi).fold(init, step) == init by {
        apply(integer_range_fold_empty((lo..hi).fold(init, step)));
    }
}

theorem append(lo: int32, hi: int32, init: Integer, step: fn(Integer, int32) -> Integer) {
    requires lo <= hi;
    requires hi < 2147483647;
    ensures (lo..hi + 1).fold(init, step) == step((lo..hi).fold(init, step), hi) by {
        apply(integer_range_fold_append((lo..hi).fold(init, step)));
    }
}

theorem sum(n: int32, init: Integer, delta: Integer) {
    requires 0 <= n;
    requires n < 2147483647;
    ensures (0..n + 1).fold(init, |a: Integer, i: int32| -> Integer { a + delta }) == (0..n).fold(init, |a: Integer, i: int32| -> Integer { a + delta }) + delta by {
        apply(append(0, n, init, |a: Integer, i: int32| -> Integer { a + delta }));
    }
}

theorem use_empty(n: int32, offset: Integer) {
    ensures (n..n).fold(0, |a: Integer, i: int32| -> Integer { a + offset }) == 0 by {
        apply(fold_empty(n, n, 0, |a: Integer, i: int32| -> Integer { a + offset }));
    }
}

theorem fixed(f: fn(Integer) -> Integer, x: Integer) {
    requires f(x) == x;
    ensures f(f(x)) == x;
}
theorem twice(g: fn(Integer) -> Integer, a: Integer) {
    requires g(a) == a;
    ensures g(g(a)) == a by { apply(fixed(g, a)); }
}
theorem use_fixed(x: Integer) {
    requires x == 1;
    ensures x == 1 by { apply(fixed(|i: Integer| -> Integer { x }, 1)); }
}

theorem truth(p: fn(int32) -> Prop, x: int32) {
    requires p(x);
    ensures p(x);
}
theorem test(x: int32) {
    let check = |i: int32| -> Prop { i == x };
    ensures x == x by { apply(truth(check, x)); }
}
```

```expect
pass
```
