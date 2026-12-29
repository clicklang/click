# An existential whose body has no value is refused

A conditional guarded by a quantified proposition has no lowered value yet.
Outside a quantifier such a comparison is refused. Under `exists` it was
read as a false body instead, so this requirement, which holds for every `x`
with `j` equal to `x`, proved `false`.

`an_existential_over_a_conditional_keeps_its_guard.md` is the counterpart
with a guard that has a value.

```click
theorem true_requirement_proves_false(x: uint32) {
    requires exists(k: uint32) { (if (exists(j: uint32) { j == x }) { 1u32 } else { 2u32 }) == 1u32 };
    ensures false by {
        let w = obtain(exists(k: uint32) { (if (exists(j: uint32) { j == x }) { 1u32 } else { 2u32 }) == 1u32 });
        close();
    }
}
```

```expect
fail: a quantified proposition cannot be the condition of an `if` expression
```
