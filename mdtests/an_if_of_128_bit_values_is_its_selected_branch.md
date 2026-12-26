# An if of 128-bit values is its selected branch

```click
theorem other_branch(x: uint128, y: uint128, b: int32) {
    requires b != 1;
    ensures to_integer(if b == 1 { x } else { y }) == to_integer(x);
}
```

```expect
fail: could not establish `to_integer((if b == 1 { x } else { y })) == to_integer(x)`
```
