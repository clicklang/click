# Sibling foralls with reused binder ids instantiate apart

Binders are numbered by binding depth, so two quantifiers side by side in one
clause bind the same identity. Each is still its own fact: instantiating one
gives that body only, and instantiating both chains them.

```click
theorem instantiate_the_second_sibling(a: Integer, b: Integer, c: Integer) {
    requires (forall (i: Integer) { i > a implies i > b }) and
        (forall (j: Integer) { j > b implies j > c });
    requires a > b;
    ensures a > c by {
        instantiate(forall (j: Integer) { j > b implies j > c }, a);
        close();
    }
}

theorem instantiate_both_siblings(a: Integer, b: Integer, c: Integer) {
    requires (forall (i: Integer) { i > a implies i > b }) and
        (forall (j: Integer) { j > b implies j > c });
    ensures a + 1 > c by {
        have a + 1 > a by { close(); }
        instantiate(forall (i: Integer) { i > a implies i > b }, a + 1);
        have a + 1 > b by { close(); }
        instantiate(forall (j: Integer) { j > b implies j > c }, a + 1);
        close();
    }
}
```

```expect
pass
```
