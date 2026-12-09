# An algebraic let binds inside an Integer expression

A `let` may bind an algebraic value inside a mathematical Integer
expression, the same as it may in a comparison. This used to be refused
with "an algebraic value is valid only as a comparison operand or match
scrutinee". The let's body is typed with the binding in scope.

```click
spec enum Step { Next(int32), Stay(int32), }

theorem a_let_of_a_step_keeps_the_integer(a: int32, s: Step) {
    requires a == 0;
    ensures (let k = s; to_integer(a)) == 0;
}
```

```expect
pass
```
