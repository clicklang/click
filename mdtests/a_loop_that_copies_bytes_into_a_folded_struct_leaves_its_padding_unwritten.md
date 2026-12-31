# A loop that copies bytes into a folded struct leaves its padding unwritten

`memcpy` copies the padding of `*from` too, which may not be written. The folded
`cell` promises the fields of `*to` and not the byte between them.

```c filename=a_loop_that_copies_bytes_into_a_folded_struct_leaves_its_padding_unwritten.c
void *memcpy(void *, const void *, unsigned long);
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
int f(struct pair *to, struct pair *from, int n) {
    unsigned char *bytes = (unsigned char *)(void *)to;
    int i;
    memset(to, 0, sizeof(*to));
    i = 0;
    while (i < n) {
        memcpy(to, from, sizeof(*to));
        i = i + 1;
    }
    return bytes[1];
}
```

```click
verifying "a_loop_that_copies_bytes_into_a_folded_struct_leaves_its_padding_unwritten.c";

resource cell(p: struct pair*) {
    owns *p;
}

int32 f(struct pair* to, struct pair* from, int32 n) {
    consumes *to;
    produces cell(to);
    views *from;
    requires 0 <= n;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    fold(cell(to));
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i and i <= n;
        owns cell(to);
        views *from;
        initialize by close();
        maintain by {
            unfold(cell(to));
            step();
            fold(cell(to));
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:this function has not initialized every byte of it
```
