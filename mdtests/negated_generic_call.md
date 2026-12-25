# Negation preserves an explicit type argument

Arithmetic expansion can introduce `-zero<T>(xs)`. The type argument under
the minus sign must denote the same type as the element of `xs`.

```click
function zero<T>(xs: List<T>) -> Integer { (0 : Integer) }

theorem negative_zero<T>(xs: List<T>) {
    ensures -zero<T>(xs) == 0 by {
        reveal(zero<T>(xs));
        close();
    }
}
```

```expect
pass
```
