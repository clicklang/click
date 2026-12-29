# A write through a stored pointer is read through its equal

`*h == p`, so `p[0]` is the element just written. It is not the cell that holds the pointer.

```c filename=a_write_through_a_stored_pointer_is_read_through_its_equal.c
int f(int **h, int *p) { (*h)[0] = 3; return p[0]; }
```

```click
verifying "a_write_through_a_stored_pointer_is_read_through_its_equal.c";

int32 f(int32** h, int32* p) {
    views *h;
    requires *h == p;
    consumes uninitialized((*h)[0..2]);
    ensures result == 3;
} by {
    step_until(function.exit);
}
```

```expect
pass
```
