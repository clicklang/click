# A block an abstract owner may hold is not compared with a pointer that may be stale

`lend` may free the block `hid(b)` holds and make another. An abstract resource
has no body to say so, and `peek` may return either block.

```c filename=t.c
struct box { int *p; };
void lend(struct box *b);
int *peek(struct box *b);
int f(struct box *b, int *q) {
    lend(b);
    int *r = peek(b);
    return q == r;
}
```

```click
verifying "t.c";

abstract resource hid(b: struct box*);

extern void lend(struct box* b) {
    owns hid(b);
}

extern int32* peek(struct box* b) {
    owns hid(b);
}

int32 f(struct box* b, int32* q) {
    owns hid(b);
    ensures result == 0 or result == 1;
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
