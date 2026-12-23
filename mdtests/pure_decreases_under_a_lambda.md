# Recursive descent works inside a lambda

The accepted counterpart of
`pure_decreases_shadowed_lambda_parameter_rejected.md`: the lambda's parameter
has its own name, so `n` inside it is still the measure.

```click
function f(n: int32) -> Integer
    decreases n
{
    if n <= 0 { 0 } else { (|step: Integer| -> Integer { f(n - 1) + step })(1) }
}

theorem one() {
    ensures f(1) == 1 by {
        reveal(f(1));
        reveal(f(0));
        close();
    }
}
```

```expect
pass
```
