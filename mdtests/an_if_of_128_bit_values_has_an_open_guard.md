# An if of 128-bit values has an open guard

A 128-bit `if` whose guard is not known is read, compared, converted and
nested like a narrower one. It used to stop with an internal error.

```click
function pick(x: uint128, y: uint128, b: int32) -> uint128 {
    if b == 1 { x } else { y }
}

theorem reads(x: uint128, y: uint128, b: int32) {
    requires b == 1;
    ensures to_integer(if b == 1 { x } else { y }) == to_integer(x);
    ensures (if b == 1 { x } else { y }) == x;
    ensures ((if b == 1 { x } else { y }) as uint64) == (x as uint64);
    ensures pick(x, y, b) == x by { reveal(pick(x, y, b)); close(); }
}

theorem signed(x: int128, y: int128, b: int32) {
    requires b != 1;
    ensures to_integer(if b == 1 { x } else { y }) == to_integer(y);
}

theorem nested(x: uint128, y: uint128, b: int32) {
    requires b == 2;
    ensures to_integer(if b == 1 { x } else { (if b == 2 { (x | y) } else { x }) })
        == to_integer((x | y));
}

theorem unknown(x: uint128, y: uint128, b: int32) {
    ensures to_integer(if b == 1 { x } else { y }) <= to_integer(x) + to_integer(y) by {
        if b == 1 { close(); } else { close(); }
    }
}
```

```expect
pass
```
