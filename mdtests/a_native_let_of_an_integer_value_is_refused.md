# A native `let` of an Integer value is refused

A `let` whose body is a C value binds a C value. An Integer value, here
`to_integer(x)`, has none, so the `let` is refused where a C value is read.

```c filename=two.c
int two(int x) {
    return 2;
}
```

```click
verifying "two.c";

int32 two(int32 x) {
    ensures result == (let k = to_integer(x); x);
}
```

```expect
fail: an Integer let expression must be lowered as a comparison operand
```
