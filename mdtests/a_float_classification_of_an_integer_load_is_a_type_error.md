# A float classification of an integer load is a type error

`isfinite(*p)` with a `uint32 *p` classifies a `uint32`, which is not a
float. The type check used to cover only a `void` function's `ensures`. In
a function that returns a value, the clause reached lowering, which read
the untyped load `*p` as no float at all and failed with "the kernel
lowering produced 0 paths, not one". Every function clause is now
type-checked.

```c filename=f.c
unsigned k(unsigned x, unsigned *p) { return x; }
```

```click
verifying "f.c";
uint32 k(uint32 x, uint32 *p) {
    ensures isfinite(*p);
}
```

```expect
fail: float classification expects a float expression in ensures clause in `k`, got uint32
```
