# Any function can copy bytes like memcpy

`mymemcpy` has the contract `memcpy` has. A caller gets from it what it gets from
`memcpy`: a local, a struct whose padding was never written, a copy of any length,
and a copy into memory the caller only borrows.

```c filename=t.c
#include <stdint.h>
void mymemcpy(void *d, const void *s, uint64_t n);
struct S { char c; int x; };

int local(void) {
    int x = 3;
    int y;
    mymemcpy(&y, &x, 4);
    return y;
}
int with_padding(int v) {
    struct S a;
    struct S b;
    a.c = 1;
    a.x = v;
    mymemcpy(&b, &a, sizeof(struct S));
    return b.x;
}
void borrowed(unsigned char *d, const unsigned char *s, uint64_t n) {
    mymemcpy(d, s, n);
}
```

```click
import click::bytes;
import click::integer;

verifying "t.c";

extern void mymemcpy(uint8 d[], const uint8 s[], uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    consumes uninitialized(d[0..n]);
    produces uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

int32 local() {
    ensures result == 3;
} by {
    step_until(call(mymemcpy, 0).entry);
    apply(bytes::decode_signed(&x));
    have defined((&x)[0]) by { close(); }
    step();
    apply(bytes::decode_signed(&y));
    have defined((&y)[0]) by { close(); }
    step_until(function.exit);
    close();
}

int32 with_padding(int32 v) {
    ensures result == v;
} by {
    step_until(call(mymemcpy, 0).entry);
    apply(bytes::decode_signed(&a.x));
    have defined(a.x) by { close(); }
    step();
    apply(bytes::representation_part(((&b) as Pointer) as (uint8*), at(call(mymemcpy, 0).entry, ((&a) as Pointer) as (uint8*)), 8u64, 4u64, 4u64));
    apply(bytes::decode_signed(&b.x));
    have defined(b.x) by { close(); }
    step_until(function.exit);
    close();
}

void borrowed(uint8* d, const uint8* s, uint64 n) {
    requires d != 0 and s != 0;
    owns uninitialized(d[0..n]);
    views s[0..n];
    ensures forall (k: uint64) { k < n implies d[k] == old(s[k]) };
} by {
    step();
    apply(bytes::copied_bytes(d, old(s), n));
    have forall (k: uint64) { k < n implies d[k] == old(s[k]) } by {
        intro() {
            intro() {
                apply(bytes::representation_byte(d, old(s), 0u64, n, k));
                close();
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
