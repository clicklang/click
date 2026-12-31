# `close()` follows a copied value back to its source

A value read from copied bytes is defined, and equals what was copied, when the
value it was copied from is. `close()` finds the fact that the bytes are equal
and applies the byte laws, so the implicit tail needs no proof line for a copy of
a struct, or for a copy of a copy. `memcpy` has no rule of its own: a function
with the same contract, and an equality the contract requires, work alike.

A local that is copied into whole (`one_word`) takes the one `have`, because the
kernel reports a read of a local no statement wrote as undefined.

```c filename=t.c
#include <stdint.h>
#include <string.h>
void mymemcpy(void *d, const void *s, uint64_t n);
struct S { char tag; int value; uint64_t wide; };

int one_copy(int v) {
    struct S a;
    struct S b;
    a.tag = 1;
    a.value = v;
    memcpy(&b, &a, sizeof(struct S));
    return b.value;
}
int two_copies(int v) {
    struct S a;
    struct S b;
    struct S c;
    a.value = v;
    memcpy(&b, &a, sizeof(struct S));
    memcpy(&c, &b, sizeof(struct S));
    return c.value;
}
uint64_t another_function(uint64_t v) {
    struct S a;
    struct S b;
    a.wide = v;
    mymemcpy(&b, &a, sizeof(struct S));
    return b.wide;
}
int one_word(int v) {
    int a;
    int b;
    a = v;
    memcpy(&b, &a, sizeof(int));
    return b;
}
int equal_bytes(const int *a, const int *b) {
    return b[1];
}
```

```click
verifying "t.c";

extern void mymemcpy(uint8 d[], const uint8 s[], uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    consumes uninitialized(d[0..n]);
    produces uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

int32 one_copy(int32 v) {
    ensures result == v;
}

int32 two_copies(int32 v) {
    ensures result == v;
}

uint64 another_function(uint64 v) {
    ensures result == v;
}

int32 one_word(int32 v) {
    ensures result == v;
} by {
    step_until(call(memcpy, 0).entry);
    step();
    have defined((&b)[0]) by { close(); }
    step_until(function.exit);
    close();
}

int32 equal_bytes(const int32* a, const int32* b) {
    views a[0..2];
    views uninitialized(b[0..2]);
    requires representation((b as (uint8*)), 0u64, 8u64)
        == representation((a as (uint8*)), 0u64, 8u64);
    ensures result == a[1];
}
```

```expect
pass
```
