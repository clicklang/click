# A bounded variable tag wider than the pointer's alignment is refused

`color & 3` can be 3. On a pointer known only to be 2-aligned, adding it can
carry into the address bits, so masking the tag off does not give the pointer
back.

```c filename=tag.c
unsigned long stamp(int32* p, unsigned long color) {
    return (unsigned long)p + (color & 3);
}
```

```click
verifying "tag.c";
unsigned long stamp(int32* p, unsigned long color) {
    requires aligned(p, 2);
    ensures ((result & ~3) as (int32 *)) == p;
}
```

```expect
fail: could not discharge its kernel obligation
```
