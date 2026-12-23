# A comparison and a generic call cannot share an ambiguous spelling

```click
theorem bad(x: uint32, y: uint32, z: uint32) {
    ensures x < y > (z);
}
```

```expect
fail: ambiguous comparison or generic call
```
