# memmove carries an unwritten byte to its new place

`un(o + 1)` may leave `o[1]` unwritten, and `o[2]` receives it.

```c filename=memmove_carries_an_unwritten_byte_to_its_new_place.c
#include <string.h>
void un(unsigned char *q);
void s1(unsigned char *q);
void f(unsigned char *o) { un(o + 1); memmove(o + 1, o, 8); }
```

```click
verifying "memmove_carries_an_unwritten_byte_to_its_new_place.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
resource byl(o: uint8*, n: uint64) { owns o[0..n]; }
extern void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }
extern void s1(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }
void f(uint8* o) { consumes o[0..9]; produces by(o, 9); ensures 0 == 0; } by { step(); step(memmove, { before: 1u64, after: 0u64 }); step(); fold(by(o, 9)); close(); }
```

```expect
fail: `fold(by(o, 9))` holds `o[0..9]` as initialized memory, but this function has not initialized every byte of it
```
