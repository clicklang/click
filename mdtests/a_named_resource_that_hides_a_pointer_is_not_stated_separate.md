# a named resource that hides a pointer is not stated separate

`t` is separate from `b`, but could be folded again around `b` under the same name.
This true fact is refused.

```c filename=a_named_resource_that_hides_a_pointer_is_not_stated_separate.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "a_named_resource_that_hides_a_pointer_is_not_stated_separate.c";

int32 f(int32* b) {
    consumes t: r(0);
    consumes *b;
    ensures result == 1;
} by {
    have separate(t, memory(*b)) by close();
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
