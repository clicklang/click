# An existential over a conditional keeps its guard

The body has a value for every witness, so the existential can be required,
opened and proved. `an_existential_whose_body_has_no_value_is_refused.md` is
the refused counterpart.

```click
theorem opened_conditional(x: uint32) {
    requires exists(k: uint32) { (if (k < x or k == x) { 1u32 } else { 2u32 }) == 1u32 };
    ensures exists(k: uint32) { k <= x } by {
        let w = obtain(exists(k: uint32) { (if (k < x or k == x) { 1u32 } else { 2u32 }) == 1u32 });
        witness(x);
        close();
    }
}

theorem witnessed_conditional(x: uint32) {
    ensures exists(k: uint32) { (if k == x { 1u32 } else { 2u32 }) == 1u32 } by {
        witness(x);
        close();
    }
}
```

```expect
pass
```
