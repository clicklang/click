# Unfolding through an equal pointer does not write later bytes

The unwritten bytes start after the first byte of `*r`, and are named from `p`.

```c filename=t.c
int f(int *p, int *r) { return *r; }
```

```click
resource box(q: int32*) { owns uninitialized(*q); }
verifying "t.c";
int32 f(int32* p, int32* r) {
    consumes (p as (uint8 *))[0..2];
    consumes uninitialized((p as (uint8 *))[2..4]);
    requires r == p;
    ensures result == result;
} by {
    fold(box(r));
    unfold(box(r));
}
```

```expect
fail: read of uninitialized storage
```
