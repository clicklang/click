# A call does not write the bytes its resource holds unwritten

`put` promises only the element it wrote. The one after both calls' elements is
in the `uninitialized` range, so reading it is undefined.

```c filename=region.c
struct arena { int32 *data; int32 length; };
struct region { struct arena *arena; int32 start; };

void put(struct region *r, int32 i);

int32 put_two(struct region *r) {
    put(r, 0);
    put(r, 1);
    return r->arena->data[r->start + 2];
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
    ensures result == result;
} by {
    step();
    step();
    unfold(region(r));
    step();
    fold(region(r));
    close();
}
```

```expect
fail: read of uninitialized storage
```
