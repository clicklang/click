# A loop condition that lends a struct leaves its padding unwritten

The call that may leave byte 1 unwritten is in the loop's condition.

```c filename=a_loop_condition_that_lends_a_struct_leaves_its_padding_unwritten.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
int update(struct pair *p, int i, int n);
int f(struct pair *p, int n) {
    unsigned char *bytes = (unsigned char *)(void *)p;
    int i;
    memset(p, 0, sizeof(*p));
    i = 0;
    while (update(p, i, n)) {
        i = i + 1;
    }
    return bytes[1];
}
```

```click
verifying "a_loop_condition_that_lends_a_struct_leaves_its_padding_unwritten.c";

extern int32 update(struct pair* p, int32 i, int32 n) {
    owns *p;
    ensures result == (if i < n { 1 } else { 0 });
}

int32 f(struct pair* p, int32 n) {
    consumes *p;
    requires 0 <= n;
    ensures 0 == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        invariant 0 <= i and i <= n;
        owns *p;
        initialize by close();
        maintain by {
            step();
            if statement(4).call(update, 0).result != 0 {
                have i < n by {
                    if i < n {
                        close();
                    } else {
                        have statement(4).call(update, 0).result == 0 by close();
                        close();
                    }
                }
                step();
                step();
                close();
            } else {
                step();
                close();
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
