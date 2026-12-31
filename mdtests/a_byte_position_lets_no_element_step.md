# A byte position lets no element step

`p` may be `&x->a[1]` of `struct { int a[2]; int b[2]; }`: byte 8 is in the struct, and `p + 2` is past the end of `a`.

```c filename=a_byte_position_lets_no_element_step.c
int f(int *p) {
    int *q = p + 2;
    return q == q;
}
```

```click
verifying "a_byte_position_lets_no_element_step.c";

int32 f(int32* p) {
    requires defined((p as (uint8*)) + 8);
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left
```
