# A tagged one-past address may be another object's address

`(unsigned long)(a + 1)` and `(unsigned long)b` are equal when the
implementation places `b` directly after `a`, as GCC and Clang do here without
optimization. The two addresses lie in different objects, but the first is not
the address of any element of `a`, so the objects alone do not decide the
comparison, and adding one tag to both words changes nothing. Previously the
distinct objects decided it `0`.

```c filename=a_tagged_one_past_address_may_be_another_objects_address.c
int a[1];
int b[1];

int tagged(unsigned long tag) {
    return (unsigned long)(a + 1) + tag == (unsigned long)b + tag;
}
```

```click
verifying "a_tagged_one_past_address_may_be_another_objects_address.c";

int32 tagged(uint64 tag) {
    ensures result == 0;
}
```

```expect
fail: `ensures result == 0` failed for
```
