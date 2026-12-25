# An unsigned word cannot use a signed operation

```click
theorem wrong() {
    ensures intn::bits<uint32>() == 32;
}
```

```expect
fail: does not satisfy `intn`
```
