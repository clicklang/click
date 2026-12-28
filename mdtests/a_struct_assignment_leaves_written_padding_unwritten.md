# A struct assignment leaves written padding unwritten

Assignment supplies no padding bits: a compiler may copy the padding of `*s`,
which nothing need have written.

```c filename=a.c
#include <string.h>
struct record { char c; int x; };
void copy1(struct record *d, const struct record *s) { memcpy(d, s, sizeof(*d)); }
int f(struct record *d, const struct record *s) {
    int r;
    unsigned char *p = (unsigned char *)(void *)d;
    p[1] = 5;
    *d = *s;
    r = p[1];
    return r;
}
```

```click
verifying "a.c";
void copy1(struct record* d, const struct record* s) { owns *d; views *s; }
int32 f(struct record* d, const struct record* s) {
    owns *d;
    views *s;
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
