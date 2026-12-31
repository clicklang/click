# A call may leave the padding of a folded struct unwritten

`owns *p` promises the fields of the struct, so `update` may assign a whole struct and
leave byte 1 unwritten. The caller reads it while `cell(p)` is still folded, and what
`memset` wrote there before the call says nothing any more.

```c filename=a_call_may_leave_the_padding_of_a_folded_struct_unwritten.c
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
verifying "a_call_may_leave_the_padding_of_a_folded_struct_unwritten.c";

resource cell(p: struct pair*) {
    owns *p;
}

extern void update(struct pair* p) {
    owns cell(p);
}

int32 f(struct pair* p) {
    consumes *p;
    ensures 0 == 0;
} by {
    step_until(call(update, 0).entry);
    fold(cell(p));
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
