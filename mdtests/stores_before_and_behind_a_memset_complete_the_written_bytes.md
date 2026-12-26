# Stores before and behind a memset complete the written bytes

The function returns all eight bytes written: two stores, a `memset`, three stores.

```c filename=stores_before_and_behind_a_memset_complete_the_written_bytes.c
#include <string.h>
void f(unsigned char *o, unsigned long n) { o[0] = 1; o[1] = 1; memset(o + 2, 0, 3); o[5] = 1; o[6] = 1; o[7] = 1; }
```

```click
verifying "stores_before_and_behind_a_memset_complete_the_written_bytes.c";
void f(uint8* o, uint64 n) {  consumes uninitialized(o[0u64..8u64]); produces o[0u64..8u64]; }
```

```expect
pass
```
