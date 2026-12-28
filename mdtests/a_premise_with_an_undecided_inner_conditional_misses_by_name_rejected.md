# A premise with an undecided inner conditional is an ordinary miss

`c >= 1` follows from `c > 3` but is not stated, so selecting the outer arm
leaves an undecided `if`. `close()` once searched again from that and ran out
of budget. It names the goal instead; `have c >= 1 by { close(); }` before it
proves the claim.

```click
theorem t(y: int64, x: int8, c: int32, g: int32) {
    requires c > 3;
    requires g == 1;
    requires (if g == 1 { if c >= 1 { y } else { x } } else { y }) == 5i64;
    ensures (if g == 1 { if c >= 1 { y } else { x } } else { y }) == y by { close(); }
}
```

```expect
fail: `close()` failed for
```
