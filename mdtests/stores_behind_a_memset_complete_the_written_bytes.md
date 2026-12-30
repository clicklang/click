# Stores behind a memset complete the written bytes

`memset` writes the first five bytes and three stores write the rest.

```c filename=stores_behind_a_memset_complete_the_written_bytes.c
#include <string.h>
void f(unsigned char *o, unsigned long n) { memset(o, 0, 5); o[5] = 1; o[6] = 1; o[7] = 1; }
```

```click
verifying "stores_behind_a_memset_complete_the_written_bytes.c";
resource bx(o: uint8*) { owns o[0u64..8u64]; }
void f(uint8* o, uint64 n) {  consumes uninitialized(o[0u64..8u64]); produces bx(o); } by { step_until(function.exit); fold(bx(o)); close(); }
```

```expect
pass
```
