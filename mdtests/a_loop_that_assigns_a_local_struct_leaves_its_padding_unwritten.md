# A loop that assigns a local struct leaves its padding unwritten

The assignment may leave byte 1 of `last` unwritten in any pass. A local needs
no clause, so the loop's clauses do not say so.

```c filename=a_loop_that_assigns_a_local_struct_leaves_its_padding_unwritten.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
int f(void) {
    struct pair from;
    struct pair last;
    unsigned char *bytes = (unsigned char *)(void *)&last;
    int i;
    from.tag = 1;
    from.value = 2;
    memset(&last, 0, sizeof(last));
    i = 0;
    while (i < 3) {
        last = from;
        i = i + 1;
    }
    return bytes[1];
}
```

```click
verifying "a_loop_that_assigns_a_local_struct_leaves_its_padding_unwritten.c";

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
