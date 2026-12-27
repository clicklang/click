# A converted conditional compares with a word of another type

`((if d == 1 { a } else { b }) as int64)` is a 64-bit word that is held only as
a written term. Compared with a word of another type it takes C's usual
arithmetic conversions, as `(a as int64)` does. In `nested` the inner `if`
joins its `int32` and `uint32` arms at `uint32`, so `-1` reads as 4294967295
before the outer `if` widens it to `int64`.

```click
theorem beside_uint32(a: uint32, b: uint32, d: int32) {
    requires d == 1;
    requires a == 7u32;
    ensures ((if d == 1 { a } else { b }) as int64) == 7u32;
}

theorem beside_int32(a: uint32, b: uint32, d: int32) {
    requires d == 1;
    requires a == 7u32;
    ensures ((if d == 1 { a } else { b }) as uint64) == 7;
}

theorem nested(x: uint32, y: int32) {
    requires y == -1;
    ensures to_integer(if 1 == 1 { (if 1 == 1 { y } else { x }) } else { 0i64 }) == 4294967295;
}
```

```expect
pass
```
