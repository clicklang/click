# A byte missed behind a memset is unwritten

Nobody writes `o[6]`.

```c filename=a_byte_missed_behind_a_memset_is_unwritten.c
#include <string.h>
void f(unsigned char *o, unsigned long n) { memset(o, 0, 5); o[5] = 1; o[7] = 1; }
```

```click
verifying "a_byte_missed_behind_a_memset_is_unwritten.c";
resource bx(o: uint8*) { owns o[0u64..8u64]; }
void f(uint8* o, uint64 n) {  consumes uninitialized(o[0u64..8u64]); produces bx(o); } by { step_until(function.exit); fold(bx(o)); close(); }
```

```expect
fail: this function has not initialized every byte of it
```
