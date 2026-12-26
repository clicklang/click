# two equal resources in one body hide different pointers

Both `r(k)` clauses of `w` hide a pointer, and nothing says it is the same one.

```c filename=two_equal_resources_in_one_body_hide_different_pointers_rejected.c
int32 f() {
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource w(k: int32) { owns r(k); owns r(k); }

verifying "two_equal_resources_in_one_body_hide_different_pointers_rejected.c";

int32 f() {
    consumes w(0);
    ensures result == 0;
} by {
    unfold(w(0));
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
