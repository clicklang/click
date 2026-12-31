# a named resource does not keep a fact about its nested pointer

`v` keeps its name when the `holds(0)` inside it is folded around `b`. It is no longer
separate from `b`.

```c filename=a_named_resource_does_not_keep_a_fact_about_its_nested_pointer.c
int f(int *b) {
    return 1;
}
```

```click
resource cell(p: int32*) { owns *p; }
resource box(p: int32*) { owns cell(p); }
resource holds(k: int32) { let q: int32* where 0 == 0; owns cell(q); }
resource outer(k: int32) { field m: int32; owns holds(k); }

verifying "a_named_resource_does_not_keep_a_fact_about_its_nested_pointer.c";

int32 f(int32* b) {
    consumes *b;
    consumes v: outer(0);
    ensures result == 1;
} by {
    have separate(v, memory(*b)) by close();
    unfold(v);
    let { q: x } = unfold(holds(0));
    fold(box(x));
    fold(cell(b));
    fold(holds(0));
    fold(v);
    have separate(v, memory(*b)) by close();
    step();
    close();
}
```

```expect
fail: a resource proposition cannot name `outer`, which hides a pointer
```
