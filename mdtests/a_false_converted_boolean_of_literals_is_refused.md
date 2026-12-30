# A false converted Boolean of literals is refused

`0u8 == 0u8` selects `false`, which converts to 0, so the claim that the
conversion is 1 does not hold.

```click
theorem converted_boolean() {
    ensures ((if 0u8 == 0u8 { false } else { true }) as int32) == 1 by { close(); }
}
```

```expect
fail: could not establish
```
