# A grown resource is separate from part of a range held at the exit

The body takes in `a[2]` as `buffer(p)` grows, so nothing stated before says what it is
separate from. At the exit the function still holds all of `b[0..4]` beside it, and
the claim names one cell of that range.

```c filename=a_grown_resource_is_separate_from_part_of_a_range_held_at_the_exit.c
struct buffer { int *data; int len; };
void grow(struct buffer *p, int *a, int *b) { p->len = 3; }
```

```click
verifying "a_grown_resource_is_separate_from_part_of_a_range_held_at_the_exit.c";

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
    ensures separate(buffer(p), memory(b[1]));
} by {
    with (buffer(p)) {
        step();
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
