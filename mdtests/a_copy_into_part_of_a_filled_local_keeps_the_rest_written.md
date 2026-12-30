# A copy into part of a filled local keeps the rest written

```c filename=block.c
#include <string.h>
struct item { int *p; int k; };
void fill(unsigned char *bytes, int n);
int sum(unsigned char *bytes, int n);

int f(struct item *from, int n)
{
    struct item items[4];
    struct item *at = items;
    unsigned char *bytes = (void *)at;
    fill(bytes, 64);
    memcpy(at + 1, from, sizeof(struct item));
    sum(bytes, 28);
    return sum(bytes + 32, 32);
}
```

Only the padding of `items[1]`, bytes 28 to 31, may be unwritten after the copy.
`sum` reads the bytes on each side of it.

```click
extern void fill(uint8* bytes, int32 n) {
    consumes uninitialized(bytes[0..n]);
    produces bytes[0..n];
}
extern int32 sum(uint8* bytes, int32 n) { views bytes[0..n]; }

verifying "block.c";

int32 f(struct item* from, int32 n) {
    views *from;
    requires 16 <= n and n <= 64;
} by {
    step_until(function.exit);
    close();
}
```

```expect
pass
```
