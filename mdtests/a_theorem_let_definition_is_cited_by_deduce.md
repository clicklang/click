# A theorem `let`'s definition is cited by `deduce`

`shorter` is an opaque value in the proof
(`mdtests/a_theorem_let_is_an_opaque_value_in_its_proof.md`). `deduce`
reads only its listed premises, and `4 <= to_integer(n)` alone says nothing
about `shorter`, so the `have` that names it is refused.

```click
theorem shifted(n: int32) {
    let shorter: Integer = to_integer(n) - 4;
    requires 4 <= n;
    ensures 0 <= shorter by {
        have 0 <= shorter by { deduce(4 <= to_integer(n)); }
        close();
    }
}
```

```expect
fail: no combination of the listed premises proves it
```
