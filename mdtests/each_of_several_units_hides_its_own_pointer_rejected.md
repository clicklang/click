# each of several units hides its own pointer

`2 of r(0)` is two resources, so opening it twice gives two pointers.

```c filename=each_of_several_units_hides_its_own_pointer_rejected.c
int32 f() {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "each_of_several_units_hides_its_own_pointer_rejected.c";

int32 f() {
    consumes 2 of r(0);
    ensures result == 0;
} by {
    let { q: a } = unfold(r(0));
    let { q: b } = unfold(r(0));
    have a == b by close();
    step();
    close();
}
```

```expect
fail: could not establish `a == b`
```
