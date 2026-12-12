# A field of a scalar call result is refused

`f` returns a `uint32`, which has no fields, so a contract reading
`statement(0).call(f, 0).result.a` is refused as a field read of any
scalar C value is.

```c filename=scalar_result.c
uint32 f(uint32 x) { return x; }
uint32 g(uint32 x) {
    uint32 y = f(x);
    return y;
}
```

```click
verifying "scalar_result.c";

uint32 f(uint32 x) {
    ensures result == x;
}

uint32 g(uint32 x) {
    ensures result == statement(0).call(f, 0).result.a;
}
```

```expect
fail: cannot read field `a` of `statement(0).call(f, 0).result`: `uint32` has no fields
```
