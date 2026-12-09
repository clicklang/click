# A float classification of an integer load is a type error

`isfinite(*p)` with a `uint32 *p` classifies a `uint32`, which is not a
float. The type check refuses this only in a `void` function's `ensures`;
in a function that returns a value, the clause reached lowering, which
read the untyped load `*p` as no float at all and failed with "the kernel
lowering produced 0 paths, not one". Elaboration now reads such a load at
its pointer's pointee type and refuses the classification, as it does for
a typed operand.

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
fail: float classification expects a float expression, got uint32
```
