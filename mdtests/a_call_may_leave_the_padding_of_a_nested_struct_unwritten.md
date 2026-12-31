# A call may leave the padding of a nested struct unwritten

`cell(p)` is read through while folded, down to the struct `inner(p)` holds, so the
padding there counts as unwritten too.

```c filename=a_call_may_leave_the_padding_of_a_nested_struct_unwritten.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
void update(struct pair *p);
int f(struct pair *p) {
    unsigned char *bytes = (unsigned char *)(void *)p;
    memset(p, 0, sizeof(*p));
    update(p);
    return bytes[1];
}
```

```click
verifying "a_call_may_leave_the_padding_of_a_nested_struct_unwritten.c";

resource inner(p: struct pair*) {
    owns *p;
}

resource cell(p: struct pair*) {
    owns inner(p);
}

extern void update(struct pair* p) {
    owns cell(p);
}

int32 f(struct pair* p) {
    consumes *p;
    ensures 0 == 0;
} by {
    step_until(call(update, 0).entry);
    fold(inner(p));
    fold(cell(p));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
