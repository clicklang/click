# A copy hands on only the padding shown written

`pad` writes padding bytes 2 and 3 of `e`, and the read takes byte 1 of the copy.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void pad(struct record *e);
int f(struct record *d, struct record *e) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    pad(e);
    memcpy(d, e, 8);
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
extern void pad(struct record* e) {
    owns *e;
    ensures defined((e as (uint8*))[2]);
    ensures defined((e as (uint8*))[3]);
}
int32 f(struct record* d, struct record* e) {
    owns *d;
    owns *e;
    ensures result == result;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    close();
}
```

```expect
fail: read of uninitialized storage
```
