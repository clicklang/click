# A loop that assigns array elements leaves their padding unwritten

Byte 13 is padding of `all[1]`, which the second pass assigns through a pointer
the body declares.

```c filename=a_loop_that_assigns_array_elements_leaves_their_padding_unwritten.c
void *memset(void *, int, unsigned long);
struct pair {
    int value;
    char tag;
};
int f(void) {
    struct pair from;
    struct pair all[3];
    unsigned char *bytes = (unsigned char *)(void *)all;
    int i;
    from.tag = 1;
    from.value = 2;
    memset(all, 0, 3 * sizeof(struct pair));
    i = 0;
    while (i < 3) {
        struct pair *element = all + i;
        *element = from;
        i = i + 1;
    }
    return bytes[13];
}
```

```click
verifying "a_loop_that_assigns_array_elements_leaves_their_padding_unwritten.c";

int32 f() {
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases 3 - to_integer(i);
        invariant 0 <= i and i <= 3;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
