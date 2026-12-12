# A pointer cast to a 32-bit integer in a requirement is a contract error

Under LP64 a pointer converts only to a 64-bit integer. A requirement that
casts one to `uint32` is refused as a contract error with that reason, not
as an internal error.

```c filename=a_pointer_cast_to_a_32_bit_integer_in_a_requirement_is_a_contract_error.c
int32 probe(int32 *p) {
    return 0;
}
```

```click
verifying "a_pointer_cast_to_a_32_bit_integer_in_a_requirement_is_a_contract_error.c";

int32 probe(int32 *p) {
    requires p as uint32 == 8u32;
    ensures result == 0;
}
```

```expect
fail: pointer-to-integer cast requires a 64-bit integer type under the LP64 profile
```
