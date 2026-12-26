# a body fact cannot name a resource that hides a pointer

Opening `w(b)` would state the fact without writing it, and the fact would then speak
of any `r(0)`.

```c filename=a_body_fact_cannot_name_a_resource_that_hides_a_pointer.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource w(b: int32*) { owns *b; owns r(0); fact separate(r(0), memory(*b)); }

verifying "a_body_fact_cannot_name_a_resource_that_hides_a_pointer.c";

int32 f(int32* b) {
    consumes w(b);
    ensures result == 1;
} by {
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `r`, which hides a pointer
```
