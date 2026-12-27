# A grown resource is not separate from the cell it took in

`buffer(p)` grows over `a[2]`, so the function no longer holds that cell beside it.

```c filename=a_grown_resource_is_not_separate_from_the_cell_it_took_in.c
struct buffer { int *data; int len; };
void grow(struct buffer *p, int *a, int *b) { p->len = 3; }
```

```click
verifying "a_grown_resource_is_not_separate_from_the_cell_it_took_in.c";

resource buffer(p: struct buffer*) {
    owns *p;
    owns p->data[0..p->len];
}

void grow(struct buffer* p, int32* a, int32* b) {
    owns buffer(p);
    consumes a[2..3];
    consumes b[0..4];
    requires p->data == a;
    requires p->len == 2;
    ensures separate(buffer(p), memory(a[2]));
} by {
    with (buffer(p)) {
        step();
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures separate(buffer(p), memory(a[2]))` failed
```
