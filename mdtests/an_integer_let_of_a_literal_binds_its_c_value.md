# An Integer `let` of a literal binds its C value

`let one: int32 = 1` around Integer arithmetic binds `one` to the C value `1`, so
`to_integer(one) + 1` is the Integer `2`.

```c filename=two.c
int two(void) {
    return 2;
}
```

```click
verifying "two.c";

int32 two() {
    ensures to_integer(result) == (let one: int32 = 1; to_integer(one) + 1);
}
```

```expect
pass
```
