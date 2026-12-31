# A loop that lends no struct keeps written padding

The loop holds `cell(p)` and no pass can touch its padding, so byte 1 is still what
`memset` wrote.

```c filename=a_loop_that_lends_no_struct_keeps_written_padding.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
void update(struct pair *p);
int f(struct pair *p, int n) {
    unsigned char *bytes = (unsigned char *)(void *)p;
    int i;
    memset(p, 0, sizeof(*p));
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return bytes[1];
}
```

```click
verifying "a_loop_that_lends_no_struct_keeps_written_padding.c";

resource cell(p: struct pair*) {
    owns *p;
}

int32 f(struct pair* p, int32 n) {
    consumes *p;
    requires 0 <= n;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    fold(cell(p));
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i and i <= n;
        owns cell(p);
        initialize by close();
        maintain by {
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
