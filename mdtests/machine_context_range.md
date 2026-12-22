# A machine calculation checks each unsuffixed literal

```click
theorem invalid(a: uint8) {
    ensures type_of((a + 256 : uint8)) == type(uint8);
}
```

```expect
fail: `256` is not a value of uint8
```
