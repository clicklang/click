# A call at an unknown place in a large range forgets it whole

The callee owns 30 elements of a large range, at a symbolic offset or through
another pointer. The caller cannot tell which cached elements it may have
written, and does not ask of each: the work does not depend on how many
elements the range has. An element outside the callee's range is still framed
across the call.

```c filename=a_call_at_an_unknown_place_in_a_large_range_forgets_it_whole.c
void fill(int32 *q) {
    q[1] = 9;
}

void fill_both(int32 *q, int32 *r) {
    q[1] = 9;
    r[1] = 9;
}

int32 at_an_offset(int32 *z, int32 n) {
    int32 v = z[5];
    fill(z + n);
    return z[5] == v;
}

int32 through_an_alias(int32 *p, int32 *z) {
    int32 v = z[5];
    fill(p);
    return z[5] == v;
}

int32 between_two(int32 *z) {
    int32 v = z[50000000];
    fill_both(z + 10, z + 99999960);
    return z[50000000] == v;
}
```

```click
verifying "a_call_at_an_unknown_place_in_a_large_range_forgets_it_whole.c";

void fill(int32 *q) {
    owns q[0..30];
}

void fill_both(int32 *q, int32 *r) {
    owns q[0..30];
    owns r[0..30];
}

int32 at_an_offset(int32 *z, int32 n) {
    requires 10 <= n;
    requires n <= 99999970;
    owns z[0..100000000];
    ensures result == 1;
} by {
    step();
    step();
    step();
    have z[5] == v;
    step();
    close();
}

int32 through_an_alias(int32 *p, int32 *z) {
    requires p == z + 50000000;
    owns z[0..100000000];
    ensures result == 1;
}

int32 between_two(int32 *z) {
    owns z[0..100000000];
    ensures result == 1;
}
```

```expect
pass
```
