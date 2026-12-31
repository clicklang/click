# A byte position shows no element position

`p` may be `&x->a[1]` of `struct { int a[2]; int b[2]; }`: byte 8 is in the struct, and `p + 2` is past the end of `a`.

```c filename=a_byte_position_shows_no_element_position.c
int f(int *p) {
    return 1;
}
```

```click
verifying "a_byte_position_shows_no_element_position.c";

int32 f(int32* p) {
    requires defined((p as (uint8*)) + 8);
    ensures defined(p + 2);
}
```

```expect
fail: unclosed goal
```
