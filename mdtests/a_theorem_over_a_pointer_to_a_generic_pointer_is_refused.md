# A proof over `T**` is refused

`T**` is a parameter type, which the trusted law `bytes::decode_pointer` uses.
A theorem with a proof is proved once for every `T`, and `p[0]` is a `T*` whose
step is unknown there, so such a theorem is refused. State it for a concrete
type.

```click
theorem step_is_eight<T>(p: T**) {
    ensures ((p[0] + 1) as Pointer) as (uint8*) == ((p[0] as Pointer) as (uint8*)) + 8;
}
```

```expect
fail: pointer element type `T` must have a C representation
```
