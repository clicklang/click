# A byte loop requires initialized storage even in padding

```c filename=copy.c
#include <string.h>
void copy(unsigned char *d, const unsigned char *s, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        d[i] = s[i];
    }
}
struct record { unsigned int tag; int *p; };
int example(void) {
    int x = 42;
    struct record p, q;
    p.tag = 1;
    p.p = &x;
    copy((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, sizeof(p));
    return 42;
}
```

```click
verifying "copy.c";
void copy(uint8* d, const uint8* s, uint64 n) {
    requires initialized(s[0..n]);
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i <= n;
        invariant representation(d[0..i]) == representation(s[0..i]);
        owns d[0..n];
    }
}
int32 example() {
    ensures result == 42;
}
```

```expect
fail: caller has not initialized every byte
```
