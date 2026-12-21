# A cast cannot hide an ill-typed query operand

```click
theorem wrong(x: int32) {
    ensures type_of(pack(x) as int32) == type(int32);
}
```

```expect
fail: cannot cast an algebraic value
```
