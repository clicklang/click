# memcpy from written bytes leaves its destination written

Each copy hands back its half of `o` written, since `s` is. The second half comes
back under the name `o` it was lent from.

```c filename=memcpy_from_written_bytes_leaves_its_destination_written.c
#include <string.h>
void f(unsigned char *o, unsigned char *s) { memcpy(o, s, 4); memcpy(o + 4, s + 4, 4); }
```

```click
verifying "memcpy_from_written_bytes_leaves_its_destination_written.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
void f(uint8* o, uint8* s) { consumes uninitialized(o[0..8]); views s[0..8]; produces by(o, 8); ensures 0 == 0; } by { step_until(function.exit); fold(by(o, 8)); close(); }
```

```expect
pass
```
