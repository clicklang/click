# A type query checks the operands of a nested comparison

```click
theorem bad_condition(a: any) {
    ensures 1 == 1 by {
        have type_of((if to_integer(a) == 0 { 1 } else { 2 } : int32)) == type(int32);
        close();
    }
}
```

```expect
fail: to_integer expects a machine integer or Nat, got any in `type_of`
```
