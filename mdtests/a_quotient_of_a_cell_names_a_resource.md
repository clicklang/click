# A quotient of a cell names a resource

A held body's fold read `*p`, so the body's quotient of it needs no written
proof that the cell is initialized. After a store, the quotient reads the value
stored.

```c filename=q.c
struct buffer { unsigned long offset; };

int keep(int *p) { return 0; }

int bump(int *p) {
    *p = 9;
    return 0;
}

int advance(struct buffer *b) {
    b->offset = 8;
    return 0;
}
```

```click
verifying "q.c";

abstract resource tok(k: int32);
abstract resource slot(k: uint64);

resource half(p: int32*) {
    owns *p;
    owns tok(*p / 2);
}

int32 keep(int32* p) {
    owns half(p);
    ensures result == 0;
}

int32 bump(int32* p) {
    owns half(p);
    requires *p == 8;
} by {
    unfold(half(p));
    step_until(function.exit);
    have *p / 2 == 4;
    fold(half(p));
}

int32 advance(struct buffer* b) {
    owns *b;
    consumes slot(5u64);
    produces slot(b->offset / 2u64 + 1u64);
} by {
    step_until(function.exit);
    have b->offset / 2u64 + 1u64 == 5u64;
}
```

```expect
pass
```
