# equal resources after a branch hide different pointers

The branch interface returns two `r(0)`, which still hide a pointer each.

```c filename=equal_resources_after_a_branch_hide_different_pointers_rejected.c
int32 f(int32 c) {
    int32 x = 0;
    if (c) {
        x = 1;
    } else {
        x = 2;
    }
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "equal_resources_after_a_branch_hide_different_pointers_rejected.c";

int32 f(int32 c) {
    consumes r(0);
    consumes r(0);
    ensures result == 0;
} by {
    step();
    step();
    branch ensuring { owns r(0); owns r(0); } {
        true => { step(); }
        false => { step(); }
    }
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
