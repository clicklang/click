# An explicit return closer proves a predicate through its body

The local unfold adds the definition equivalence. The closer proves the body
and uses that equivalence to establish the original predicate claim.

```c filename=echo.c
int32 echo(int32 x) { return x; }
```

```click
predicate same(a: int32, b: int32) { a == b }

verifying "echo.c";

int32 echo(int32 x) {
    ensures same(result, x);
} by {
    step();
    reveal(same(result, x));
    close();
}
```

```expect
pass
```
