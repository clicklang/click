# A range to a conditional bound covers its items

The bound `if b == 1 { n } else { 0u64 }` is a `uint64`, as `n` is. Its type
was not found, and the item was read as an `int32`.

```click
theorem c(n: uint64, b: int32) {
    ensures (0..if b == 1 { n } else { 0u64 }).all(|k| { to_integer(k) <= 2147483647 });
}
```

```expect
fail: could not establish `(0..(if b == 1 { n } else { 0u64 })).all(|k| { to_integer(k) <= 2147483647 })`
```
