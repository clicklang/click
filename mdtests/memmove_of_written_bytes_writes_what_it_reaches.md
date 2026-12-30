# memmove of written bytes writes what it reaches

`o[8]` was unwritten. It receives `o[7]`, so all nine bytes are written.

```c filename=memmove_of_written_bytes_writes_what_it_reaches.c
#include <string.h>
void un(unsigned char *q);
void s1(unsigned char *q);
void f(unsigned char *o) { memmove(o + 1, o, 8); }
```

```click
import click::bytes;

verifying "memmove_of_written_bytes_writes_what_it_reaches.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
resource byl(o: uint8*, n: uint64) { owns o[0..n]; }
extern void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
extern void s1(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void f(uint8* o) { consumes o[0..8]; consumes uninitialized(o[8..9]); produces by(o, 9); ensures 0 == 0; } by { step(memmove, { before: 1u64, after: 0u64 }); apply(bytes::copied_bytes(o + 1, old(o), 8u64)); step(); fold(by(o, 9)); close(); }
```

```expect
pass
```
