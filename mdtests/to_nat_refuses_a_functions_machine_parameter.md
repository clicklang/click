# `to_nat` refuses a function's machine parameter

`n` is a `uint64`, so it needs `to_integer(n)` before `to_nat`.

```click
function depth(n: uint64) -> Bool {
    to_nat(n) == Nat::Zero
}

theorem depth_of_zero() {
    ensures depth(0u64) by { close(); }
}
```

```expect
fail: to_nat expects an Integer
```
