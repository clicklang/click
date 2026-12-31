# A folded struct a call returns is read by its field bytes

The call leaves the padding unwritten, and the fields written: `cell(p)` promises them.

```c filename=a_folded_struct_a_call_returns_is_read_by_its_field_bytes.c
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
    return bytes[0];
}
```

```click
verifying "a_folded_struct_a_call_returns_is_read_by_its_field_bytes.c";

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
pass
```
