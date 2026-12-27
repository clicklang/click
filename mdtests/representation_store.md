# One-byte assignment preserves a disjoint representation

```c filename=frame.c
#include <string.h>
void update(unsigned char *d, const unsigned char *s, size_t n, size_t i) {
    d[i] = s[i];
}
```

```click
verifying "frame.c";
void update(uint8* d, const uint8* s, uint64 n, uint64 i) {
    requires i < n;
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[i..i + 1]) == old(representation(s[i..i + 1]));
    ensures representation(s[0..n]) == old(representation(s[0..n]));
} by {
    step();
    have representation(d[i..i + 1]) == old(representation(s[i..i + 1])) by { close(); }
    have separate(statement(0).footprint, memory(s[0u64..n])) by {
        deduce(separate(memory(d[i]), memory(s[0u64..n])));
    }
    have representation(s[0..n]) == old(representation(s[0..n])) by { close(); }
}
```

```expect
pass
```
