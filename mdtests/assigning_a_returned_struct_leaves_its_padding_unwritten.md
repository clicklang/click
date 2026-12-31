# Assigning a returned struct leaves its padding unwritten

Nothing says what the padding of a struct a call returns holds, so the
assignment may leave byte 1 of `*p` unwritten.

```c filename=assigning_a_returned_struct_leaves_its_padding_unwritten.c
void *memset(void *, int, unsigned long);
struct pair {
    char tag;
    int value;
};
struct pair make(void);
int f(struct pair *p) {
    unsigned char *bytes = (unsigned char *)(void *)p;
    memset(p, 0, sizeof(*p));
    *p = make();
    return bytes[1];
}
```

```click
verifying "assigning_a_returned_struct_leaves_its_padding_unwritten.c";

extern struct pair make() {
    ensures result.value == 2;
}

int32 f(struct pair* p) {
    owns *p;
    ensures 0 == 0;
} by {
    step_until(function.exit);
    close();
}
```

```expect
fail:read of uninitialized storage
```
