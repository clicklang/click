# An if has one type whatever its guard

Branches of two integer types are converted to one type before the guard
selects a branch, as `type_of` types the `if`. An `int32` branch beside a
`uint32` one is read as `uint32`, by an open guard and by a closed one.

```click
function pick(x: int32, y: uint32, b: int32) -> Integer {
    to_integer(if b == 1 { x } else { y })
}

theorem the_static_type(x: int32, y: uint32, b: int32) {
    ensures type_of(if b == 1 { x } else { y }) == type(uint32);
}

theorem an_open_guard(x: int32, y: uint32, b: int32) {
    requires b == 1;
    ensures pick(x, y, b) == to_integer((x as uint32)) by {
        reveal(pick(x, y, b));
        close();
    }
}

theorem a_closed_guard(x: int32, y: uint32) {
    ensures pick(x, y, 1) == to_integer((x as uint32)) by {
        reveal(pick(x, y, 1));
        close();
    }
}

theorem narrow_branches_widen(x: int8, y: uint8, b: int32) {
    requires b == 1;
    ensures to_integer(if b == 1 { x } else { y }) == to_integer(x);
}

theorem a_promoted_branch(x: int8, b: int32) {
    requires b != 1;
    ensures to_integer(if b == 1 { (x | (1 : int8)) } else { x }) == to_integer(x);
}

theorem a_signed_wide_branch(x: uint32, y: int64, b: int32) {
    requires b == 1;
    ensures to_integer(if b == 1 { x } else { y }) == to_integer(x);
}
```

```expect
pass
```
