# A quantifier over an unsupported operation is refused

The kernel has no `uint128` bitwise `&`, so it cannot evaluate
`(x & x) == x`. That is not evidence that no `x` satisfies it: every `x`
does. Lowering the existential to `false` would let `obtain` prove anything
from a premise that holds, so the statement is refused instead, as the same
comparison is refused outside a quantifier.

```click
theorem no_value_is_its_own_conjunction() {
    ensures (exists (x: uint128) { (x & x) == x }) implies false by {
        intro() {
            let w = obtain(exists (x: uint128) { (x & x) == x });
            close();
        }
    }
}
```

```expect
fail: runtime error
```
