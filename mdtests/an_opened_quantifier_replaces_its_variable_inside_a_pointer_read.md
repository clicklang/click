# An opened quantifier replaces its variable inside a pointer read

One entry of `pp` is null. That says nothing about the others, but `intro`
and `obtain` used to keep the bound variable in the address the pointer
`pp[i]` is read from, so the opened fact and the opened goal were the same
equation.

```click
theorem every_entry_is_null(pp: int32**) {
    requires exists (i: int32) { pp[i] == 0 };
    ensures forall (i: int32) { pp[i] == 0 } by {
        let w = obtain(exists (i: int32) { pp[i] == 0 });
        intro() { close(); }
    }
}
```

```expect
fail: could not establish `pp[i] == 0`
```
