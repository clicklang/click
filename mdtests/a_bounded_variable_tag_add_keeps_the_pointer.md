# Adding a bounded variable tag to a pointer's word keeps the pointer

A tag such as `color & 1` is bounded by its own structure. Adding it to an
aligned pointer's word keeps the pointer, just as `|` with the same tag does.

```c filename=tag.c
unsigned long stamp(int32* p, unsigned long color) {
    return (unsigned long)p + (color & 1);
}
```

```click
verifying "tag.c";
unsigned long stamp(int32* p, unsigned long color) {
    requires aligned(p, 8);
    ensures ((result & ~3) as (int32 *)) == p;
}
```

```expect
pass
```
