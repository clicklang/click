# A struct conditional does not read a neighbor

`c ? *(p + k) : z` copies the pair at index `k`, so the result is not the first
pair's field when `k` is 1.

```c filename=a_struct_conditional_does_not_read_a_neighbor.c
struct pair { int32 x; int32 y; };

int32 assigned(struct pair* p, struct pair z, int32 k, int32 c) {
    struct pair v;
    v = c ? *(p + k) : z;
    return v.y;
}
```

```click
verifying "a_struct_conditional_does_not_read_a_neighbor.c";

int32 assigned(struct pair* p, struct pair z, int32 k, int32 c) {
    requires k == 1;
    views p[0..2];
    requires c == 1;
    requires p[0].y == 5 and p[1].y == 6;
    ensures result == p[0].y;
}
```

```expect
fail: `ensures result == p[0]->y` failed
```
