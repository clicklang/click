# Match conjunct labels by comparison and fact identity

```click
theorem mirrored(x: int32, y: int32, z: int32) {
    requires x == y;
    requires z > 0;
    ensures x == y and z > 0 by {
        all {
            0 < z => { close(); }
            y == x => { close(); }
        }
    }
}

theorem widths(a: uint8, b: uint8, m: Integer, n: Integer, x: double, y: double) {
    requires a != b;
    requires m <= n;
    requires x < y;
    ensures a != b and m <= n and x < y by {
        all {
            y > x => { close(); }
            n >= m => { close(); }
            b != a => { close(); }
        }
    }
}

theorem grouped(x: int32, y: int32, z: int32) {
    requires x > 0 and y > 0;
    requires z > 0;
    ensures (x > 0 and y > 0) and z > 0 by {
        have h: x > 0 and y > 0;
        all {
            z > 0 => { close(); }
            h => { close(); }
        }
    }
}
```

```expect
pass
```
