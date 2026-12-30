# Bytes copied into fresh storage are folded written

`by` promises written bytes, not values of another type.

```c filename=bytes_copied_into_fresh_storage_are_folded_written.c
#include <stdlib.h>
#include <string.h>
void sink(unsigned char *o);
void f(unsigned char *s) { unsigned char *o = malloc(8); if (o == 0) { return; } memcpy(o, s, 8); sink(o); free(o); }
```

```click
import click::bytes;

verifying "bytes_copied_into_fresh_storage_are_folded_written.c";
resource by(o: uint8*, n: int32) { owns o[0..n]; }
extern void sink(uint8* o) { owns by(o, 8); }
void f(uint8* s) { views s[0..8]; } by { step(); step(); branch { true => { step(); close(); } false => {} } step(); apply(bytes::copied_bytes(o, old(s), 8u64)); fold(by(o, 8)); step(); unfold(by(o, 8)); step_until(function.exit); close(); }
```

```expect
pass
```
