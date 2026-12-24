# An overwrite loses the fragment even after a direct copy

```c filename=copy.c
#include <string.h>
void copy(unsigned char *d, const unsigned char *s, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        d[i] = s[i];
        d[i] = 0;
    }
}
```

```click
import click::bytes;
verifying "copy.c";
void copy(uint8* d, const uint8* s, uint64 n) {
    views s[0..n];
    owns uninitialized(d[0..n]);
    ensures representation(d[0..n]) == old(representation(s[0..n]));
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i <= n;
        invariant representation(s[0..n]) == old(representation(s[0..n]));
        invariant representation(d[0..i]) == representation(old(s), 0, i);
        owns d[0..n];
        initialize by {
            apply(bytes::representation_empty(d, 0u64, old(s), 0u64));
        }
        maintain by {
            apply(bytes::representation_slice(s, old(s), 0u64, n, i, i + 1));
            step();
            have separate(statement(0).statement(0).footprint, memory(s[0u64..n])) by {
                deduce(separate(memory(d[i]), memory(s[0u64..n])));
            }
            have representation(s[0..n]) ==
                at(statement(0).statement(0).entry, representation(s[0..n])) by { close(); }
            step();
            have separate(statement(0).statement(1).footprint, memory(s[0u64..n])) by {
                deduce(separate(memory(d[i]), memory(s[0u64..n])));
            }
            have representation(s[0..n]) ==
                at(statement(0).statement(1).entry, representation(s[0..n])) by { close(); }
            have representation(d[i..i + 1]) == representation(old(s), i, i + 1) by { close(); }
            apply(bytes::representation_join(d, old(s), 0u64, i, i + 1));
            step();
        }
    }
    have at(loop(0).head, i) == n by { close(); }
}
```

```expect
fail: could not establish `representation(d, i, (i + 1)) == representation(old(s), i, (i + 1))`
```
