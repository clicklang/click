# stdlib nat rejects arbitrary equality

```click
theorem invalid(a: Nat, b: Nat) {
    ensures a == b by close();
}
```

```expect
fail: 2:5 (in invalid)
```

