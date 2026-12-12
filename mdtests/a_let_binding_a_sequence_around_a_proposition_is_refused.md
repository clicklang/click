# A `let` binding a sequence around a proposition is refused

A proposition `let k = [1]; true` binds its value as a C value, which a
sequence value is not. The clause is refused as any C use of a sequence
value is, not as an internal error.

```click
theorem t(a: int32) {
    ensures (let k = [1]; true);
}
```

```expect
fail: a sequence value is only valid as an operand of `==` or `!=`
```
