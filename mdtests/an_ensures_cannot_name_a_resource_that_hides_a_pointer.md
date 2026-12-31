# an ensures cannot name a resource that hides a pointer

The caller would keep the fact across a later fold of `v`.

```c filename=an_ensures_cannot_name_a_resource_that_hides_a_pointer.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource holds(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource outer(k: int32) { field m: int32; owns holds(k); }

verifying "an_ensures_cannot_name_a_resource_that_hides_a_pointer.c";

int32 f(int32* b) {
    owns *b;
    consumes holds(0);
    produces v: outer(0);
    ensures separate(v, memory(*b));
} by {
    let v = fold(outer(0), { m: 1 });
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `outer`, which hides a pointer
```
