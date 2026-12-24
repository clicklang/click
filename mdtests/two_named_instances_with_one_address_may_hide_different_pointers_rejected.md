# two named instances with one address may hide different pointers

Both pointers have the address `w`. One past the end of an object can have the
address of another, so that does not make them one pointer.

```c filename=two_named_instances_with_one_address_may_hide_different_pointers_rejected.c
int32 f(unsigned long w) {
    return 0;
}
```

```click
resource r(w: uint64) { let q: int32* where address(q) == w; }

verifying "two_named_instances_with_one_address_may_hide_different_pointers_rejected.c";

int32 f(uint64 w) {
    consumes s: r(w);
    consumes t: r(w);
    ensures result == 0;
} by {
    unfold(s);
    unfold(t);
    have s.q == t.q by close();
    step();
    close();
}
```

```expect
fail: could not establish `s.q == t.q`
```
