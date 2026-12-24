# two instances received with equal arguments hide different pointers

The caller gives two `r(0)`. Nothing says they hide the same pointer, and they
own separate cells.

```c filename=two_instances_received_with_equal_arguments_hide_different_pointers_rejected.c
int32 f(void) {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "two_instances_received_with_equal_arguments_hide_different_pointers_rejected.c";

int32 f() {
    consumes r(0);
    consumes r(0);
    ensures result == 0;
} by {
    let { q: a } = unfold(r(0));
    let { q: c } = unfold(r(0));
    have a == c by close();
    step();
    close();
}
```

```expect
fail: could not establish `a == c`
```
