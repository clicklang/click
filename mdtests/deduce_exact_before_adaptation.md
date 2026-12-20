# A later direct match wins over an earlier adaptable theorem

The name `exact` also checks that the expanded whole call parses as a theorem.

```click
predicate small(x: int32) { x <= 10 }

theorem adaptable(x: int32) {
    requires x <= 10;
    ensures small(x) by { reveal(small(x)); close(); }
}

theorem exact(x: int32) {
    requires x <= 7;
    ensures small(x) by { reveal(small(x)); close(); }
}

theorem test(x: int32) {
    requires x <= 7;
    ensures small(x) by { deduce(x <= 7); }
    ensures small(x) by { apply(exact(x)); close(); }
}
```

```expect
pass
```
