# A later universal can establish a returned allocation identity

The caller keeps the second element while lending the first and passing
the allocation token. The first guarantee identifies the block under a
condition about the returned contents. The second supplies that exact
condition. The call needs both before it can keep the second element live.

```c filename=box.c
struct box {
    int32* data;
};

int32* box_take(struct box* box) {
    return box->data;
}

void box_release(struct box* box) {
    int32 *p = box_take(box);
    free(p);
}
```

```click
resource half_boxed(box: struct box*) {
    owns *box;
    owns allocation(box->data, 8);
    owns box->data[0..1];
}

verifying "box.c";

int32* box_take(struct box* box) {
    requires box != 0;
    consumes half_boxed(box);
    produces *box;
    ensures (forall (k: int32) {
        0 <= k and k < 1 implies result[k] == old(box->data[k])
    }) implies result == old(box->data);
    ensures forall (k: int32) {
        0 <= k and k < 1 implies result[k] == old(box->data[k])
    };
    produces allocation(result, 8);
    produces result[0..1];
} by {
    unfold(half_boxed(box));
}

void box_release(struct box* box) {
    requires box != 0;
    consumes half_boxed(box);
    produces *box;
    consumes box->data[1..2];
}
```

```expect
pass
```
