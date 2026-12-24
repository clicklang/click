# two named resources with equal arguments are separate

`s` and `t` have the same arguments and hide a pointer each. Their names tell a
separation fact which is which.

```c filename=two_named_resources_with_equal_arguments_are_separate.c
int f(void) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "two_named_resources_with_equal_arguments_are_separate.c";

int32 f() {
    consumes s: r(0);
    consumes t: r(0);
    ensures result == 1;
} by {
    have separate(s, t) by close();
    step();
    close();
}
```

```expect
pass
```
