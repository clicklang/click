# A pointer in an embedded struct of an owned object reads back as a pointer

`owns *node` holds the whole `struct outer`, whose first field `rb` is an
embedded `struct link`. The holding's cells are the object's scalar leaves:
`rb.left` is an 8-byte pointer cell at offset 0, not an `int32` cell standing
for the embedded struct. So `node->rb.left` reads back through the held object
when `opt(node->rb.left)` is returned, after a call that only views it.

```c filename=r.c
struct link { struct link *left; struct link *right; };
struct outer { struct link rb; int size; };
int peek(struct outer *node) { if (node->rb.left) { return 1; } return 0; }
int call(struct outer *node) { return peek(node); }
```

```click
resource opt(p: struct link*) {
    field value: int32;
    if p != 0 {
        owns (p as (uint8 *) as (struct outer *))->size;
        fact (p as (uint8 *) as (struct outer *))->size == value;
    }
}
verifying "r.c";
int32 peek(struct outer* node) {
    requires node != 0;
    views node->rb.left;
    owns l: opt(node->rb.left);
    ensures l.value == old(l.value);
}
int32 call(struct outer* node) {
    requires node != 0;
    owns *node;
    owns l: opt(node->rb.left);
    ensures l.value == old(l.value);
} by {
    step(peek, { l: l });
}
```

```expect
pass
```
