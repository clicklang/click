# a named resource that hides a pointer is separate from a cell beside it

`t` names the one `r(0)` the fact is about, so the fact can be stated.

```c filename=a_named_resource_that_hides_a_pointer_is_separate_from_a_cell_beside_it.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }

verifying "a_named_resource_that_hides_a_pointer_is_separate_from_a_cell_beside_it.c";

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
pass
```
