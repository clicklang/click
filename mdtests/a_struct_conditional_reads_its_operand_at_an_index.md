# A struct conditional reads its operand at an index

The value of `c ? *(p + k) : z` is copied into a temporary. `p + k` and `k` are
read before that temporary exists, whether the conditional is assigned,
initializes a local, or is a call argument.

```c filename=a_struct_conditional_reads_its_operand_at_an_index.c
struct pair { int32 x; int32 y; };

int32 second(struct pair v) {
    return v.y;
}

int32 assigned(struct pair* p, struct pair z, int32 k, int32 c) {
    struct pair v;
    v = c ? *(p + k) : z;
    return v.y;
}

int32 initialized(struct pair* p, struct pair z, int32 k, int32 c) {
    struct pair v = c ? z : *(p + k);
    return v.y;
}

int32 passed(struct pair* p, struct pair z, int32 k, int32 c) {
    return second(c ? *(p + k) : z);
}
```

```click
verifying "a_struct_conditional_reads_its_operand_at_an_index.c";

int32 second(struct pair v) {
    ensures result == v.y;
}

int32 assigned(struct pair* p, struct pair z, int32 k, int32 c) {
    requires 0 <= k and k < 2;
    views p[0..2];
    requires c == 1;
    ensures result == p[k].y;
}

int32 initialized(struct pair* p, struct pair z, int32 k, int32 c) {
    requires 0 <= k and k < 2;
    views p[0..2];
    requires c == 0;
    ensures result == p[k].y;
}

int32 passed(struct pair* p, struct pair z, int32 k, int32 c) {
    requires 0 <= k and k < 2;
    views p[0..2];
    requires c == 1;
    ensures result == p[k].y;
}
```

```expect
pass
```
