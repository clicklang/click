# A backwards copy extends a suffix and transports a complete pointer

```c filename=copy.c
#include <string.h>
void copy(unsigned char *d, const unsigned char *s, size_t n) {
    for (size_t i = n; i > 0;) {
        --i;
        d[i] = s[i];
    }
}
int example(void) {
    int x = 42;
    int *p = &x, *q;
    copy((unsigned char *)(void *)&q, (const unsigned char *)(void *)&p, sizeof(p));
    return *q;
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
        decreases i;
        invariant i <= n;
        invariant representation(s[0..n]) == old(representation(s[0..n]));
        invariant representation(d[i..n]) == representation(old(s), i, n);
        owns d[0..n];
        initialize by {
            apply(bytes::representation_empty(d, n, old(s), n));
        }
        maintain by {
            step();
            have i + 1 == at(loop(0).head, i) by { close(); }
            apply(bytes::representation_slice(s, old(s), 0u64, n, i, i + 1));
            step();
            have separate(statement(0).statement(1).footprint, memory(s[0u64..n])) by {
                deduce(separate(memory(d[i]), memory(s[0u64..n])));
            }
            have representation(s[0..n]) ==
                at(statement(0).statement(1).entry, representation(s[0..n])) by { close(); }
            have representation(d[i..i + 1]) == representation(old(s), i, i + 1) by { close(); }
            apply(bytes::representation_join(d, old(s), i, i + 1, n));
        }
    }
    have at(loop(0).head, i) == 0u64 by { close(); }
}
int32 example() {
    ensures result == 42;
} by {
    step_until(call(copy, 0).entry);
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
