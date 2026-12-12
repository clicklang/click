# A double array view stays within the named member

```c filename=double_array_view_bounds.c
struct samples {
    union {
        double values[1];
        char bytes[16];
    } storage;
};

void inspect(struct samples *p) {}
```

```click
verifying "double_array_view_bounds.c";

void inspect(struct samples *p) {
    views p->storage.values[0..2];
    ensures true;
}
```

```expect
fail: the clause's range of 8-byte elements reaches outside the 8-byte subobject its pointer designates
```
