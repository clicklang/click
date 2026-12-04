# An equally wide argument with different signedness needs a conversion

```click
function f(k: uint8) -> uint8 { k }

theorem wrong_signedness(n: int8) {
    requires forall (k: uint8) { f(k) == k };
    ensures f(0u8) == 0u8 by {
        instantiate(forall (k: uint8) { f(k) == k }, n);
    }
}
```

```expect
fail: `instantiate` argument did not evaluate to uint8
```
