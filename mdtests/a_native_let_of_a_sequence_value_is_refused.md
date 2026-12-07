# A native `let` of a sequence value is refused

A `let` whose body is a C value binds a C value. A sequence is compared, not
read as a C value, so the `let` is refused.

```c filename=two.c
int two(int x) {
    return 2;
}
```

```click
verifying "two.c";

int32 two(int32 x) {
    ensures result == (let s = [1, 2]; x);
}
```

```expect
fail: a sequence value is only valid as an operand of `==` or `!=`
```
