# A byte a call unwrote behind a memset is unwritten

`ux` may leave `o[7]`, which was stored before it, unwritten.

```c filename=a_byte_a_call_unwrote_behind_a_memset_is_unwritten.c
void ux(unsigned char *q, unsigned long k);
#include <string.h>
void f(unsigned char *o, unsigned long n) { memset(o, 0, 5); o[5] = 1; o[6] = 1; o[7] = 1; ux(o + 7, 1); }
```

```click
verifying "a_byte_a_call_unwrote_behind_a_memset_is_unwritten.c";
extern void ux(uint8* q, uint64 k) { consumes q[0u64..k]; produces uninitialized(q[0u64..k]); }
resource bx(o: uint8*) { owns o[0u64..8u64]; }
void f(uint8* o, uint64 n) {  consumes uninitialized(o[0u64..8u64]); produces bx(o); } by { step_until(function.exit); fold(bx(o)); close(); }
```

```expect
fail: this function has not initialized every byte of it
```
