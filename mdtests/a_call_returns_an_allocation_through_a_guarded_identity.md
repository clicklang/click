# Returning a borrowed allocation while the caller keeps one element

The caller keeps the second element of an eight-byte allocation. The callee
receives the first element and the allocation authority. The caller needs
to know the returned allocation is the same one before it can free it.
The caller knows the data pointer is non-null, which establishes the
conditional premise of the first guarantee. Its conclusion supplies the
premise of the second. The later guarantee about contents is independent
of allocation identity.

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
    requires box->data != 0;
    consumes half_boxed(box);
    produces *box;
    ensures (box != 0 implies old(box->data) != 0) implies result != 0;
    ensures result != 0 implies result == old(box->data);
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
    requires box->data != 0;
    consumes half_boxed(box);
    produces *box;
    consumes box->data[1..2];
}
```

```expect
pass
```
