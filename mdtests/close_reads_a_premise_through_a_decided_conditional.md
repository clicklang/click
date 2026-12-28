# `close()` reads a premise through a decided conditional

The two arms join at a wider type, so the premise holds a converted arm:
`(if c == 1 { y as int64 } else { x }) == 5i64`. Once the guard is decided,
`close()` states the premise with the selected arm in place of the `if` and
goes on from there.

```click
theorem signed(y: int32, x: int64) {
    requires to_integer(if 1 == 1 { y } else { x }) == 5;
    ensures y == 5 by { close(); }
}

theorem unsigned(y: uint32, x: uint64) {
    requires (if 1 == 1 { y } else { x }) <= 5u64;
    ensures y <= 5u32 by { close(); }
}

theorem byte(y: uint8, x: int8) {
    requires to_integer(if 1 == 1 { y } else { x }) == 5;
    ensures y == (5 as uint8) by { close(); }
}

theorem decided_by_a_fact(y: int32, x: int64, c: int32) {
    requires c == 1;
    requires to_integer(if c == 1 { y } else { x }) == 5;
    ensures y == 5 by { close(); }
}

theorem listed(y: int32, x: int64, c: int32) {
    requires c == 1;
    requires to_integer(if c == 1 { y } else { x }) < 5;
    ensures to_integer(y) < 5 by {
        deduce(to_integer(if c == 1 { y } else { x }) < 5, c == 1);
    }
}

theorem else_arm(y: int32, x: int64, c: int32) {
    requires c != 1;
    requires to_integer(if c == 1 { x } else { y }) == 5;
    ensures y == 5 by { close(); }
}
```

```expect
pass
```
