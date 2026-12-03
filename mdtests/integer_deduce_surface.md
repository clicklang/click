# Integer goals close by `deduce`

```click
theorem integer_deduce_success(x: Integer) {
    ensures x + 1 > x by {
        deduce();
    }
}

theorem integer_constant_deduce(x: Integer) {
    ensures 0 == 0 by {
        deduce();
    }
}
```

```expect
pass
```
