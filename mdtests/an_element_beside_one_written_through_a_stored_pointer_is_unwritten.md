# An element beside one written through a stored pointer is unwritten

Only `p[0]` was written.

```c filename=an_element_beside_one_written_through_a_stored_pointer_is_unwritten.c
int f(int **h, int *p) { (*h)[0] = 3; return p[1]; }
```

```click
verifying "an_element_beside_one_written_through_a_stored_pointer_is_unwritten.c";

int32 f(int32** h, int32* p) {
    views *h;
    requires *h == p;
    consumes uninitialized((*h)[0..2]);
} by {
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
