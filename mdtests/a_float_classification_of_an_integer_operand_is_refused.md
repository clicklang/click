# A float classification of an integer operand is refused

`isfinite(x)` classifies a floating-point value. In a C function's contract,
whose names take their C types, an integer operand is refused as the checker
refuses one in a theorem, rather than leaving the kernel lowering with no
path.

```c filename=classify_integer.c
uint32 f(uint32 x) {
    return x;
}
```

```click
verifying "classify_integer.c";

uint32 f(uint32 x) {
    ensures isfinite(x);
}
```

```expect
fail: float classification expects a float expression in ensures clause in `f`, got uint32
```
