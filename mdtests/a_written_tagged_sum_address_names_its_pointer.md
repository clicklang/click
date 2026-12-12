# A written tagged sum, masked and cast, names its pointer

This is the spelling the raiser gives a rewritten address word. It lowers back
to the same pointer whether the tag is a constant or bounded by its own
structure.

```c filename=tag.c
void keep(int32* p, unsigned long color) { }
```

```click
verifying "tag.c";
void keep(int32* p, unsigned long color) {
    requires aligned(p, 8);
    ensures (((p as uint64 + (color & 1u64)) & 18446744073709551612u64) as (int32 *)) == p;
}
```

```expect
pass
```
