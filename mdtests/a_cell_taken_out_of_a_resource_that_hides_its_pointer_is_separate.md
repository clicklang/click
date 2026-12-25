# a cell taken out of a resource that hides its pointer is separate

`cell(x)` says what it covers, so a fact about it can be stated.

```c filename=a_cell_taken_out_of_a_resource_that_hides_its_pointer_is_separate.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource holds(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource outer(k: int32) { field m: int32; owns holds(k); }

verifying "a_cell_taken_out_of_a_resource_that_hides_its_pointer_is_separate.c";

int32 f(int32* b) {
    consumes *b;
    consumes holds(0);
    ensures result == 1;
} by {
    let { q: x } = unfold(holds(0));
    have separate(cell(x), memory(*b)) by close();
    step();
    close();
}
```

```expect
pass
```
