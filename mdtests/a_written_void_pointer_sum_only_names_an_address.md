# A written `void *` sum only names an address

`q + 1` in a proposition is an address, as it is for an `int *` or a byte
cast: it asks for no bytes behind `q`. Only the C's own sum owes that its
result stays in the object, as
`a_void_pointer_sum_needs_the_bytes_it_passes.md` shows.

```c filename=a_written_void_pointer_sum_only_names_an_address.c
int zero(void *q) { return 0; }
```

```click
verifying "a_written_void_pointer_sum_only_names_an_address.c";
int32 zero(void *q) {
    ensures result == 0;
} by {
    have q + 1 == q + 1 by close();
    have q - 1 == q - 1 by close();
    step();
    close();
}
```

```expect
pass
```
