# two named resources that hide a pointer are not stated separate

`s` and `t` are separate, but a name does not say what its resource covers. This
true fact is refused.

```c filename=two_named_resources_that_hide_a_pointer_are_not_stated_separate.c
int f(void) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "two_named_resources_that_hide_a_pointer_are_not_stated_separate.c";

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
fail: a resource proposition cannot name `r`, which hides a pointer
```
