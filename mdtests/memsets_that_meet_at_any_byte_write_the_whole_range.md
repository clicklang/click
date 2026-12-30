# memsets that meet at any byte write the whole range

The two calls write bytes 0 to 5 and 5 to 8.

```c filename=memsets_that_meet_at_any_byte_write_the_whole_range.c
#include <string.h>
void f(unsigned char *o) { memset(o, 0, 5); memset(o + 5, 0, 3); }
```

```click
verifying "memsets_that_meet_at_any_byte_write_the_whole_range.c";
resource b8(o: uint8*) { owns o[0..8]; }
resource by(o: uint8*, n: int32) { owns o[0..n]; }
void f(uint8* o) { consumes uninitialized(o[0..8]); produces b8(o); ensures 0 == 0; } by { step_until(function.exit); fold(b8(o)); close(); }
```

```expect
pass
```
