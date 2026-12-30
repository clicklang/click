# Snapshot equalities are ordinary proof facts

The theorem combines constructor injectivity and transitivity on snapshots.
The first function uses a callee's guarantee without promising a copy.
The second returns a length after the call. Its caller uses the snapshot
postcondition to read a complete pointer. The third discharges an ordinary
view's initialization obligation with an explicit fact about a raw view.

```c filename=facts.c
#include <string.h>

void observe(unsigned char *d, const unsigned char *s, size_t n) {
    memcpy(d, s, n);
}

size_t copy_size(unsigned char *d, const unsigned char *s, size_t n) {
    size_t length = n;
    memcpy(d, s, length);
    return length;
}

void checked(unsigned char *d, const unsigned char *s, size_t n) {
    copy_size(d, s, n);
}

int example(void) {
    int x = 42;
    int *p = &x, *q;
    copy_size((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, sizeof(p));
    return *q;
}
```

```click
import click::bytes;
verifying "facts.c";

spec enum Saved { Bytes(Representation) }

theorem same_snapshot(a: Representation, b: Representation, c: Representation) {
    requires a == b;
    requires Saved::Bytes(c) == Saved::Bytes(b);
    ensures c == a;
}

void observe(uint8* d, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    owns uninitialized(d[0..n]);
    ensures true;
} by {
    step();
    have old(representation(s[0..n])) == representation(d[0..n]) by {
        close();
    }
}

uint64 copy_size(uint8* d, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures result == n;
    ensures representation(d[0..n]) == old(representation(s[0..n]));
} by {
    step_until(call(memcpy, 0).entry);
    step();
    apply(bytes::copied_bytes(d, old(s), n));
    step();
    have forall (k: uint64) { 0u64 <= k and k < n implies defined(d[k]) } by { close(); }
    close();
}

void checked(uint8* d, const uint8* s, uint64 n) {
    requires n == 0u64 implies d != 0;
    requires n == 0u64 implies s != 0;
    views uninitialized(s[0..n]);
    requires forall (k: uint64) { 0u64 <= k and k < n implies defined(s[k]) };
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

int32 example() {
    ensures result == 42;
} by {
    step_until(call(copy_size, 0).entry);
    apply(bytes::decode_pointer(&p));
    have defined((&p)[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(&q));
    have defined((&q)[0]) by { close(); }
    have q == &x by { close(); }
    step();
    close();
}
```

```expect
pass
```
