# memmove of a written range of any length writes its destination

The length is only known by its bounds.

```c filename=memmove_of_a_written_range_of_any_length_writes_its_destination.c
#include <string.h>
void un(unsigned char *q);
void s1(unsigned char *q);
void f(unsigned char *o, unsigned char *s, unsigned long n) { memmove(o, s, n); }
```

```click
import click::bytes;

verifying "memmove_of_a_written_range_of_any_length_writes_its_destination.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
resource byl(o: uint8*, n: uint64) { owns o[0..n]; }
extern void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
extern void s1(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void f(uint8* o, uint8* s, uint64 n) { consumes uninitialized(o[0..n]); owns s[0..n]; requires 1 <= n; requires n <= 100; produces byl(o, n); ensures 0 == 0; } by { step(memmove, { before: n, after: 0u64 }); apply(bytes::copied_bytes(o, old(s), n)); step(); fold(byl(o, n)); close(); }
```

```expect
pass
```
