# A one-past address may be another object's address

`(unsigned long)(a + 1)` and `(unsigned long)b` are equal when the
implementation places `b` directly after `a`, as GCC and Clang do here without
optimization. The two addresses lie in different objects, but the first is not
the address of any element of `a`, so the objects alone do not decide the
comparison. Previously the distinct objects decided it `0`.

```c filename=a_one_past_address_may_be_another_objects_address.c
int a[1];
int b[1];

int adjacent(void) { return (unsigned long)(a + 1) == (unsigned long)b; }
```

```click
verifying "a_one_past_address_may_be_another_objects_address.c";

int32 adjacent() {
    ensures result == 0;
}
```

```expect
fail: `ensures result == 0` failed for
```
