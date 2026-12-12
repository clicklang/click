# Sibling foralls with reused binder ids do not mix

Two quantifiers side by side in one clause bind the same identity, but
instantiating the first yields only the first body: it does not give the
second's conclusion.

```click
theorem the_first_sibling_does_not_give_the_second(a: Integer, b: Integer, c: Integer) {
    requires (forall (i: Integer) { i > a implies i > b }) and
        (forall (j: Integer) { j > b implies j > c });
    requires a > b;
    ensures a > c by {
        instantiate(forall (i: Integer) { i > a implies i > b }, a);
        close();
    }
}
```

```expect
fail: could not establish
```
