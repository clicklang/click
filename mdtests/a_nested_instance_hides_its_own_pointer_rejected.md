# a nested instance hides its own pointer

The `r(0)` inside `big(0)` is not the `r(0)` held beside it. Taking their
pointers to be equal would fold a body that owns one cell twice.

```c filename=a_nested_instance_hides_its_own_pointer_rejected.c
int32 f(void) {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource big(k: int32) { owns r(k); }

verifying "a_nested_instance_hides_its_own_pointer_rejected.c";

int32 f() {
    consumes big(0);
    consumes r(0);
    ensures result == 0;
} by {
    let { q: a } = unfold(r(0));
    unfold(big(0));
    let { q: c } = unfold(r(0));
    have a == c by close();
    step();
    close();
}
```

```expect
fail: could not establish `a == c`
```
