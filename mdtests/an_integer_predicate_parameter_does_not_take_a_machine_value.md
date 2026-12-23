# A predicate's exact parameter still requires an explicit observation

```click
predicate equals_one(n: Integer) { n == 1 }

theorem machine_argument(a: uint8) {
    requires a == 1;
    ensures equals_one(a);
}
```

```expect
fail: predicate `equals_one` argument 0 expects Integer
```
