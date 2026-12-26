# a call views one of two equal resources

The caller holds two `r(0)`, and the callee views either one.

```c filename=a_call_views_one_of_two_equal_resources.c
void look() {
}

int32 f() {
    look();
    return 0;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "a_call_views_one_of_two_equal_resources.c";

void look() {
    views r(0);
} by {
    step_until(function.exit);
    close();
}

int32 f() {
    owns r(0);
    owns r(0);
    ensures result == 0;
} by {
    step();
    step();
    close();
}
```

```expect
pass
```
