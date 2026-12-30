# A copied value reads back through `decode`

`memcpy` promises equal snapshots. `bytes::decode_signed`,
`bytes::decode_unsigned` and `bytes::decode_pointer` each say that a typed read
is a function of the snapshot. Apply the law to the source before the copy and
to the destination after it. A caller that only views the source holds no cell
that the call could transfer, so the proofs name the law.

```c filename=copy.c
#include <string.h>

struct pair {
    int x;
    int y;
};

void copy_int(int *d, const int *s) {
    memcpy(d, s, sizeof(int));
}

void copy_byte(signed char *d, const signed char *s) {
    memcpy(d, s, sizeof(signed char));
}

void copy_short(unsigned short *d, const unsigned short *s) {
    memcpy(d, s, sizeof(unsigned short));
}

void copy_word(unsigned long *d, const unsigned long *s) {
    memcpy(d, s, sizeof(unsigned long));
}

void copy_struct_pointer(struct pair **d, struct pair **s) {
    memcpy(d, s, sizeof(*d));
}

int copy_to_local(const int *s) {
    int y;
    memcpy(&y, s, sizeof(y));
    return y;
}

int follow_copied_pointer(int **s) {
    int *q;
    memcpy(&q, s, sizeof(q));
    return *q;
}

void copy_four_bytes(int *a, const int *b) {
    memcpy(a, b, 4);
}

void through_a_wrapper(int *d, const int *s) {
    copy_four_bytes(d, s);
}
```

```click
import click::bytes;

verifying "copy.c";

void copy_int(int32 *d, const int32 *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

void copy_byte(int8 *d, const int8 *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

void copy_short(uint16 *d, const uint16 *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_unsigned(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_unsigned(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

void copy_word(uint64 *d, const uint64 *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_unsigned(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_unsigned(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

void copy_struct_pointer(struct pair **d, struct pair **s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_pointer(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_pointer(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}

int32 copy_to_local(const int32 *s) {
    views *s;
    ensures result == s[0];
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    step();
    apply(bytes::decode_signed(&y));
    have defined((&y)[0]) by { close(); }
    step();
    close();
}

int32 follow_copied_pointer(int32 **s) {
    views *s;
    views **s;
    ensures result == old(**s);
} by {
    apply(bytes::decode_pointer(s));
    have defined(s[0]) by { close(); }
    step();
    step();
    apply(bytes::decode_pointer(&q));
    have defined((&q)[0]) by { close(); }
    have q == old(s[0]) by close();
    step();
    close();
}

void copy_four_bytes(int32 *a, const int32 *b) {
    owns *a;
    views *b;
    ensures representation(a as (uint8*), 0u64, 4u64)
        == old(representation(b as (uint8*), 0u64, 4u64));
} by {
    have defined(b[0]) by { close(); }
    step();
    apply(bytes::decode_signed(old(b)));
    apply(bytes::decode_signed(a));
    have defined(a[0]) by { close(); }
    step();
    close();
}

void through_a_wrapper(int32 *d, const int32 *s) {
    owns *d;
    views *s;
    ensures d[0] == old(s[0]);
} by {
    apply(bytes::decode_signed(s));
    have defined(s[0]) by { close(); }
    step();
    apply(bytes::decode_signed(d));
    have defined(d[0]) by { close(); }
    step();
    close();
}
```

```expect
pass
```
