# memsets that leave a byte do not write the whole range

Byte 7 is not written.

```c filename=memsets_that_leave_a_byte_do_not_write_the_whole_range.c
#include <string.h>
void f(unsigned char *o) { memset(o, 0, 5); memset(o + 5, 0, 2); }
```

```click
verifying "memsets_that_leave_a_byte_do_not_write_the_whole_range.c";
resource b8(o: uint8*) { owns o[0..8]; }
resource by(o: uint8*, n: int32) { owns o[0..n]; }
void f(uint8* o) { consumes uninitialized(o[0..8]); produces b8(o); ensures 0 == 0; } by { step_until(function.exit); fold(b8(o)); close(); }
```

```expect
fail: has not initialized every byte of it
```
