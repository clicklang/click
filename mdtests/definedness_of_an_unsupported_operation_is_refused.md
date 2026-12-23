# Definedness of an unsupported operation is refused

`a & a` is defined for every `uint128` value. The kernel has no `uint128`
bitwise `&`, so it can neither prove nor refute that, and
`not defined(a & a)` must not be provable.

```click
theorem conjunction_is_undefined(a: uint128) {
    ensures not defined(a & a) by { close(); }
}
```

```expect
fail: runtime error
```
