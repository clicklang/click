# A shadowing Integer does not inherit the outer value's premises

```click
theorem shadow_does_not_inherit(n: Integer) {
    requires n == 7;
    ensures forall (k: Integer) { k == k } by {
        intro(n) {
            have n == 7 by close();
            close();
        }
    }
}
```

```expect
fail: n == 7
```
