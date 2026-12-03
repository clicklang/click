# A false Integer goal is refused by `deduce`

```click
theorem integer_deduce_false(x: Integer) {
    ensures x > x + 1 by {
        deduce();
    }
}

theorem integer_constant_deduce_false(x: Integer) {
    ensures 1 == 0 by {
        deduce();
    }
}
```

```expect
fail: `deduce`
```
