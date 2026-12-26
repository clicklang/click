# a loop invariant cannot name a resource that hides a pointer

`v` is folded in the body, so the function's entry does not hold it.

```c filename=a_loop_invariant_cannot_name_a_resource_that_hides_a_pointer.c
int f(int *b) {
    int i;
    i = 0;
    while (i < 1) {
        i = i + 1;
    }
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource holds(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource outer(k: int32) { field m: int32; owns holds(k); }

verifying "a_loop_invariant_cannot_name_a_resource_that_hides_a_pointer.c";

int32 f(int32* b) {
    owns *b;
    consumes holds(0);
    ensures result == 1;
} by {
    let v = fold(outer(0), { m: 1 });
    step();
    step();
    loop {
        decreases 1 - i;
        invariant 0 <= i;
        invariant separate(v, memory(*b));
        owns v: outer(0);
        initialize by { close(); }
        maintain by { step(); close(); }
    }
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `outer`, which hides a pointer
```
