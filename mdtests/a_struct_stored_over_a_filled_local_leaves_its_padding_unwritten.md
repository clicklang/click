# A struct stored over a filled local leaves its padding unwritten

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
    fill(bytes, n);
    *at = *from;
    return sum(bytes, n);
}
```

`fill` wrote the first `n` bytes. The assignment may leave any value, or none, in
bytes 12 to 15, which `sum` reads.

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
fail:holds its range as initialized
```
