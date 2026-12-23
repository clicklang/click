# A `uint64` universal beside a `uint32` index

The implicit closer does not instantiate the universal at `x`; `instantiate`
does. The goal is reported as unproved.

```c filename=uint32_index.c
int f(int *p, unsigned x) { return p[x]; }
```

```click
verifying "uint32_index.c";

int32 f(int32* p, uint32 x) {
    views p[0..16];
    requires x < 16u32;
    requires forall (k: uint64) { k < 16u64 implies p[k] == 7 };
    ensures result == 7;
}
```

```expect
fail: `ensures result == 7` failed
```
