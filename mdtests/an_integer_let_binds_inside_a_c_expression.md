# An Integer let binds inside a C expression

A `let` may bind a mathematical Integer inside a C expression, as it may
inside an Integer one. The body is the C value `a`, so the comparison is a
C comparison. This used to be refused with "an Integer let expression must
be lowered as a comparison operand".

```click
function inc(n: Integer) -> Integer { n + 1 }

theorem a_let_of_an_integer_keeps_the_c_value(a: int32) {
    ensures (let k = inc(1); a) == a;
}
```

```expect
pass
```
