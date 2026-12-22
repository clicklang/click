# Raise definedness guards generated from a callee comparison

The subtraction in the second requirement generates a definedness check
before either written requirement. The caller must be able to prove its
non-null guard using the loaded pointer in the actual arguments.

```c filename=call.c
struct buf { const unsigned char *content; };
void go(struct buf *b) { take(b->content + 1, b->content + 7); }
```

```click
verifying "call.c";
extern void take(const uint8* p, const uint8* q) {
    requires same_allocation(p, q);
    requires 6i64 <= q - p;
    ensures 1 == 1;
}
void go(struct buf* b) {
    views b->content;
    views b->content[0u64..8u64];
    requires b->content != 0;
} by { step(); step(); }
```

```expect
pass
```
