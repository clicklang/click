# A loop that lends a folded struct leaves its padding unwritten

The read after the loop goes through the folded `cell(p)`, which promises only the fields.

```c filename=a_loop_that_lends_a_folded_struct_leaves_its_padding_unwritten.c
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
        update(p);
        i = i + 1;
    }
    return bytes[1];
}
```

```click
verifying "a_loop_that_lends_a_folded_struct_leaves_its_padding_unwritten.c";

resource cell(p: struct pair*) {
    owns *p;
}

extern void update(struct pair* p) {
    owns cell(p);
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
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
