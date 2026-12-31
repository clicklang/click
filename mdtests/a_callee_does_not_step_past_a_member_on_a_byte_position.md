# A callee does not step past a member on a byte position

The caller can show byte 8 from the struct it holds. The callee's `p + 2` is past the end of `a`.

```c filename=a_callee_does_not_step_past_a_member_on_a_byte_position.c
struct s {
    int a[2];
    int b[2];
};

int g(int *p) {
    int *q = p + 2;
    return q == q;
}

int f(struct s *x) {
    return g(&x->a[1]);
}
```

```click
verifying "a_callee_does_not_step_past_a_member_on_a_byte_position.c";

int32 g(int32* p) {
    requires defined((p as (uint8*)) + 8);
    ensures result == 1;
}

int32 f(struct s* x) {
    owns *x;
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left
```
