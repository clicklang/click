# A decided conditional does not equal one with another arm

`z` is any value, so the two sides differ where `g` is not 1.

```click
theorem another_arm(y: int32, w: int64, z: int32, g: int32) {
    ensures (if 1 == 1 { y } else { w }) == (if g == 1 { y } else { z }) by {
        close();
    }
}
```

```expect
fail: could not establish
```
