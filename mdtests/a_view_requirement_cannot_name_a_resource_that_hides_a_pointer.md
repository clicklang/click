# a view requirement cannot name a resource that hides a pointer

`viewable(r(0))` does not say which `r(0)` can be read.

```c filename=a_view_requirement_cannot_name_a_resource_that_hides_a_pointer.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }


verifying "a_view_requirement_cannot_name_a_resource_that_hides_a_pointer.c";

int32 f(int32* b) {
    consumes r(0);
    requires viewable(r(0));
    ensures result == 1;
} by {
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
