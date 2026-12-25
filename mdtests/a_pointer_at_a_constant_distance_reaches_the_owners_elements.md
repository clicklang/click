# A pointer at a constant distance reaches the owner's elements

`p` is `z + 10`, so `p[1]` is `z[11]`, which the caller owns under `z`. The
access is found there with no call or `rewrite` to name it.

```c filename=a_pointer_at_a_constant_distance_reaches_the_owners_elements.c
int32 write(int32 *p, int32 *z) {
    p[1] = 7;
    return p[1];
}

int32 last(int32 *p, int32 *z) {
    p[9] = 7;
    return p[9];
}

int32 read(int8 *p, int8 *z) {
    int8 v = p[1];
    return p[1] == v;
}
```

```click
verifying "a_pointer_at_a_constant_distance_reaches_the_owners_elements.c";

int32 write(int32 *p, int32 *z) {
    requires p == z + 10;
    owns z[0..20];
    ensures result == 7;
}

int32 last(int32 *p, int32 *z) {
    requires p == z + 10;
    owns z[0..20];
    ensures result == 7;
}

int32 read(int8 *p, int8 *z) {
    requires p == z + 100000;
    views z[0..100040];
    ensures result == 1;
}
```

```expect
pass
```
