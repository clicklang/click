# an aggregate copy leaves no stale value in a field it cannot carry

Struct assignment copies every member (C11 6.5.16.1p2). This record
contains a union, so its assignment goes through the kernel's aggregate
copy. The destination's `float *` initially points to a local array.
Copying a null pointer into it makes the final comparison true. The stale
pointer would make this incorrect postcondition provable.

```c filename=aggregate_copy_skipped_field_rejected.c
union payload {
    int32 number;
    int32* pointer;
};

struct packet {
    int32 tag;
    union payload payload;
    float* data;
};

int32 aggregate_copy_skipped_field_rejected(struct packet* source) {
    float storage[1];
    struct packet destination;
    destination.tag = 1;
    destination.data = storage;
    destination = *source;
    return destination.tag * 10 + (destination.data == 0);
}
```

```click
verifying "aggregate_copy_skipped_field_rejected.c";

int32 aggregate_copy_skipped_field_rejected(struct packet* source) {
    requires source->tag == 2;
    requires source->data == 0;
    owns source->tag;
    owns source->payload.number;
    owns source->data;
    ensures result == 20;
}
```

```expect
fail: left side evaluated to old(source->tag) * 10 + 1, right side evaluated to 20
```
