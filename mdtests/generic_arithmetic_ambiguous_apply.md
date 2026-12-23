# An unsuffixed numeral cannot choose a calculation in apply

```click
theorem reflexive<T>(x: T, y: T) {
    ensures x == x;
}

theorem ambiguous(x: uint32) {
    ensures true by {
        apply(reflexive(1, x + 1));
        close();
    }
}
```

```expect
fail: ambiguous arithmetic in theorem `reflexive` argument for `T`
```
