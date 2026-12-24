# Arithmetic on a field of generic type is exact in a comparison

The type of a field declared `T` is known once the constructor's arguments
are. In a comparison that does arithmetic, a machine value there is read as
an exact Integer, an `Integer` stays one, and a pointer keeps its C meaning.

```c filename=generic_field.c
int probe(unsigned n, unsigned long m, int *p) { return 0; }
```

```click
verifying "generic_field.c";

spec enum Opt<T> { Some(T), None, }
spec enum Pair<A, B> { Both(A, B), }

int32 probe(uint32 n, uint64 m, int32* p) {
    requires n == 4294967295u32;
    requires m == 18446744073709551615u64;
    ensures match Opt::Some(n) { Opt::Some(x) => x + 1, Opt::None => 1 } == 4294967296;
    ensures match Opt::Some(n) { Opt::Some(x) => x + 1, Opt::None => 1 } > n;
    ensures match Opt::Some(to_integer(n)) { Opt::Some(x) => x + 1, Opt::None => 1 } == 4294967296;
    ensures match Pair::Both(n, m) { Pair::Both(a, b) => a + b } == 18446744078004518910;
    ensures match Opt::Some(n) { Opt::Some(x) => (x + 1 : uint32), Opt::None => 1u32 } == 0;
    ensures match Opt::Some(p) { Opt::Some(q) => q + 1, Opt::None => p } == p + 1;
}
```

```expect
pass
```
