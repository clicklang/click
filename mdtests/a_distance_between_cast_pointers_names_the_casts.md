# A distance between cast pointers names the casts

No local holds the converted pointers, so the requirement carries the
conversions: without them `p - (p + k)` would count bytes.

```c filename=t.c
long f(char *p, int k) {
    return (int *)(void *)p - (int *)(void *)(p + k);
}
```

```click
verifying "t.c";

int64 f(char* p, int32 k) {
    requires 0 <= k and k <= 4;
    views p[0..8];
    ensures result == 0;
}
```

```expect
fail: unproved obligation: `defined((p as (int32 *) - (p + k) as (int32 *)))`
```
