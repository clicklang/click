# A call returns unwritten bytes reached through two pointers

The body of `region` names its unwritten range through `*(r->arena)`, which
the same body owns. That cell is written, since the clause is plain, so the
range can be named again when a call returns the folded resource, although the
caller's memory by then holds unwritten bytes. The second call starts there.

```c filename=region.c
struct arena { int32 *data; int32 length; };
struct region { struct arena *arena; int32 start; };

void put(struct region *r, int32 i);

int32 put_two(struct region *r) {
    put(r, 0);
    put(r, 1);
    return 0;
}
```

```click
verifying "region.c";

resource region(r: struct region*) {
    owns *r;
    owns *(r->arena);
    owns uninitialized(r->arena->data[0..r->arena->length]);
    fact 0 <= r->start;
    fact r->start < 90;
    fact r->arena->length == 100;
}

extern void put(struct region* r, int32 i) {
    requires 0 <= i and i < 4;
    owns region(r);
    ensures r->arena->data == old(r->arena->data);
    ensures defined(r->arena->data[r->start + i]);
}

int32 put_two(struct region* r) {
    owns region(r);
    ensures result == 0;
    ensures defined(r->arena->data[r->start + 1]);
}
```

```expect
pass
```
