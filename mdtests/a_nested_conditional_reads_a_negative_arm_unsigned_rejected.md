# A nested conditional does not read a negative arm as written

The inner `if` joins `int32` and `uint32` at `uint32`, so the value is
4294967295 and not `-1`.

```click
theorem nested(x: uint32, y: int32) {
    requires y == -1;
    ensures to_integer(if 1 == 1 { (if 1 == 1 { y } else { x }) } else { 0i64 }) == -1;
}
```

```expect
fail: could not establish
```
