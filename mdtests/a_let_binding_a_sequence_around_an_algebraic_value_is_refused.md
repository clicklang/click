# A `let` binding a sequence around an algebraic value is refused

The body of `let t = [1]; s` is an algebraic value, and lowering reads the
bound value as a C value, which a sequence value is not. The comparison is
refused as any C use of a sequence value is, not as an internal error.

```click
spec enum Step { Next(int32), Stay(int32), }

theorem t(s: Step) {
    ensures (let t = [1]; s) == s;
}
```

```expect
fail: a sequence value is only valid as an operand of `==` or `!=`
```
