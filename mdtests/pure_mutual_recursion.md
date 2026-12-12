# mutually recursive pure functions share decreasing natural measures

```click
function even(n: int32) -> int32
    decreases n
{
    if n <= 0 { 1 } else { odd(n - 1) }
}

function odd(n: int32) -> int32
    decreases n
{
    if n <= 0 { 0 } else { even(n - 1) }
}

theorem four_is_even() {
    ensures even(4) == 1 by {
        reveal(even(4));
        reveal(odd(4 - 1));
        reveal(even((4 - 1) - 1));
        reveal(odd(((4 - 1) - 1) - 1));
        reveal(even((((4 - 1) - 1) - 1) - 1));
        close();
    }
}

theorem three_is_odd() {
    ensures odd(3) == 1 by {
        reveal(odd(3));
        reveal(even(3 - 1));
        reveal(odd((3 - 1) - 1));
        reveal(even(((3 - 1) - 1) - 1));
        close();
    }
}
```

```expect
pass
```
