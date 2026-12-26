# A range item has its endpoints' type

The item of `(0i64..n).all` and `.any` is an `int64`, and that of a `uint32`
range a `uint32`, so an introduction, an instance and a witness are too. An
`int32` beside a wider endpoint takes the wider type.

```click
theorem below(n: int64) {
    ensures (0i64..n).all(|k| { k < n }) by { intro(j) { close(); } }
}

theorem at_one(n: uint32, i: uint32) {
    requires (0u32..n).all(|k| { k != 3000000000u32 });
    requires i < n;
    ensures i != 3000000000u32 by {
        have 0u32 <= i;
        instantiate((0u32..n).all(|k| { k != 3000000000u32 }), i);
        close();
    }
}

theorem some_item(n: int64) {
    requires n > 3000000000i64;
    ensures (0..n).any(|k| { k == 3000000000i64 }) by {
        witness(3000000000i64);
        close();
    }
}
```

```expect
pass
```
