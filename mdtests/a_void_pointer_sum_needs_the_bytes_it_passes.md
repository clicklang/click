# A `void *` sum needs the bytes it passes

The C returns `q - 1`. Nothing in the contract says a byte precedes `q`, and
for a `q` at the start of its object the sum is undefined.

```c filename=a_void_pointer_sum_needs_the_bytes_it_passes.c
void *prev(void *q) { return q - 1; }
```

```click
verifying "a_void_pointer_sum_needs_the_bytes_it_passes.c";
void *prev(void *q) {
    ensures result == q - 1;
} by {
    step();
    close();
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
