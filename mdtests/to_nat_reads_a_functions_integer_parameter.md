# `to_nat` reads a function's Integer parameter

`steps` converts its own `Integer` parameter `n` inside its body, under the
branch that makes `n` nonnegative. A theorem already accepts the same term.

```click
function depth(n: Nat) -> Integer
    decreases n
{
    match n {
        Nat::Zero => 0,
        Nat::Succ(m) => 1 + depth(m),
    }
}

function steps(n: Integer) -> Integer {
    if 0 <= n { depth(to_nat(n)) } else { 0 }
}

theorem steps_is_depth(n: Integer) {
    requires 0 <= n;
    ensures steps(n) == depth(to_nat(n)) by {
        reveal(steps(n));
        close();
    }
}
```

```expect
pass
```
