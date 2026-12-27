# A wide cursor advanced by a narrow count reads its sum

C adds a byte or `int` count as an `int32` index, while the bounds are stated
on the `uint64` index `k + n`. `integer::uint8_pointer_add_int32_as_uint64`
and its `int32` element form relate the two.

```c filename=advance.c
int byte_step(unsigned char *p, unsigned long k, unsigned char n) {
    unsigned char *in = p + k;
    in += n;
    return in[0];
}
int int_step(int *p, unsigned long k, int n) {
    int *in = p + k;
    in += n;
    return in[0];
}
```

```click
import click::integer;
verifying "advance.c";
int32 byte_step(uint8* p, uint64 k, uint8 n) {
    requires k < 10u64;
    requires n < 10u8;
    views p[0u64..20u64];
    ensures result == p[k + (n as uint64)];
} by {
    step_until(statement(1).entry);
    apply(integer::uint8_pointer_add_associate_uint64(p, k, (n as uint64)));
    apply(integer::uint8_pointer_add_int32_as_uint64(in, (n as int32)));
    have k + (n as uint64) < 20u64 by close();
    have in + (n as int32) == p + (k + (n as uint64)) by close();
    step_until(function.exit);
    close();
}
int32 int_step(int32* p, uint64 k, int32 n) {
    requires k < 10u64;
    requires 0 <= n;
    requires n < 10;
    views p[0u64..20u64];
    ensures result == p[k + (n as uint64)];
} by {
    step_until(statement(1).entry);
    apply(integer::int32_pointer_add_associate_uint64(p, k, (n as uint64)));
    apply(integer::int32_pointer_add_int32_as_uint64(in, n));
    have k + (n as uint64) < 20u64 by close();
    have in + n == p + (k + (n as uint64)) by close();
    step_until(function.exit);
    close();
}
theorem largest_index(p: uint64*) {
    ensures p + 2147483647 == p + 2147483647u64 by {
        apply(integer::uint64_pointer_add_int32_as_uint64(p, 2147483647));
    }
}
```

```expect
pass
```
