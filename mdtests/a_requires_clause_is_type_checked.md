# A requires clause is type-checked

A `requires` clause, and the `ensures` of a function that returns a value,
are type-checked as every other clause is. They used to skip expression
type validation. An ill-typed clause then reached elaboration: `x.a` for a
`uint32 x` panicked in debug builds, because the two contexts that
elaborate the clause disagreed on it, and other forms stopped with
"internal error: elaboration could not type this ...". A field read of a C
scalar is now a type error where the clause is checked.

```c filename=g.c
unsigned g(unsigned x) { return x; }
```

```click
verifying "g.c";
uint32 g(uint32 x) {
    requires x.a == 1;
    ensures result == x;
}
```

```expect
fail: cannot read field `a` of `x` in requires clause in `g`
```
