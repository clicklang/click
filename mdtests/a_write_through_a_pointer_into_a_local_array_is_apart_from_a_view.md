# A write through a pointer into a local array is apart from a view

`(B + 8) + k` adds to the pointer twice. The proof must state that this place
is apart from what `v` views, without folding the two additions into
`B[8 + k]`, which is a different address term.

```c filename=t.c
#include <string.h>
void one(unsigned char *p);

int store(unsigned char *v, int k) {
    unsigned char B[16];
    unsigned char *z = B + 8;
    z[k] = 1;
    return 0;
}

int store_after_an_index(unsigned char *v, int k) {
    int B[16];
    int *z = B + k;
    z[8] = 1;
    return 0;
}

int fill(unsigned char *v, int k) {
    unsigned char B[16];
    memset(B, 0, 16);
    memset(B + 8 + k, 0, 1);
    return 0;
}

int call(unsigned char *v, int k) {
    unsigned char B[16];
    one(B + 8 + k);
    return 0;
}
```

```click
verifying "t.c";

extern void one(uint8* p) {
    owns uninitialized(p[0..1]);
}

int32 store(uint8* v, int32 k) {
    requires 0 <= k and k <= 7;
    views v[0..1];
    ensures result == 0;
}

int32 store_after_an_index(uint8* v, int32 k) {
    requires 0 <= k and k <= 7;
    views v[0..1];
    ensures result == 0;
}

int32 fill(uint8* v, int32 k) {
    requires 0 <= k and k <= 7;
    views v[0..1];
    ensures result == 0;
}

int32 call(uint8* v, int32 k) {
    requires 0 <= k and k <= 7;
    views v[0..1];
    ensures result == 0;
}
```

```expect
pass
```
