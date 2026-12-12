# An Integer `let` of a sequence value is refused

A `let` around Integer arithmetic binds an Integer or a C value. A sequence
is neither, so the `let` is refused.

```c filename=two.c
int two(int x) {
    return 2;
}
```

```click
verifying "two.c";

int32 two(int32 x) {
    ensures to_integer(result) == (let s = [1, 2]; 2);
}
```

```expect
fail: a sequence value is only valid as an operand of `==` or `!=`
```
