# two named instances hide different pointers

The two `r(0)` have equal arguments, which does not make their pointers equal.

```c filename=two_named_instances_hide_different_pointers_rejected.c
int32 f(void) {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "two_named_instances_hide_different_pointers_rejected.c";

int32 f() {
    consumes s: r(0);
    consumes t: r(0);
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
