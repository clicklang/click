# A cast checks the annotation inside its operand

```click
function invalid(x: int32) -> uint8 {
    (x + 1 : uint8) as uint8
}
```

```expect
fail: has type `int32`
```
