# An address displaced from its object may be zero

`address(bytes + k)` wraps modulo 2^64, so it is zero when `k` is the negation
of the array's own address. The array is not at address zero, but that says
nothing about an arbitrary displacement. Previously the array's object decided
the comparison for every `k`, which contradicts
`integer::uint8_pointer_add_address_uint64`.

```c filename=an_address_displaced_from_its_object_may_be_zero.c
unsigned char bytes[8];

int zero(void) { return 0; }
```

```click
verifying "an_address_displaced_from_its_object_may_be_zero.c";

int32 zero() {
    ensures forall (k: uint64) { address(bytes + k) != 0u64 };
}
```

```expect
fail: `ensures forall (k: uint64) { address((bytes + k)) != 0u64 }` failed for
```
