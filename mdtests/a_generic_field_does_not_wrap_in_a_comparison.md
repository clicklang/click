# Arithmetic on a field of generic type does not wrap in a comparison

`Opt::Some(n)` holds a `uint32` in a field declared as `T`. The comparison
does arithmetic, so it compares exact Integers: at the largest `n`, where
`inc` returns 0, `x + 1` is 4294967296 and not 0. The clause is false there,
as it is for a field declared `uint32`
(`mdtests/a_generic_field_in_a_comparison_is_exact.md` has the true clauses).

```c filename=inc.c
unsigned inc(unsigned n) { return n + 1; }
```

```click
verifying "inc.c";

spec enum Opt<T> { Some(T), None, }

uint32 inc(uint32 n) {
    ensures result == 0 implies
        match Opt::Some(n) { Opt::Some(x) => x + 1, Opt::None => 1 } == 0;
}
```

```expect
fail: Opt::Some(x) => (to_integer(x) + 1), Opt::None() => 1 } : Integer) == 0
```
