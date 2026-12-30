# Copying from a struct does not write its padding

`o[1]` is a padding byte of `*s`. The clause says nothing about it, and the copy only reads it.

```c filename=copying_from_a_struct_does_not_write_its_padding.c
#include <string.h>
struct P { char c; int x; };
int f(struct P *s, struct P *t, unsigned char *o) { memcpy(t, s, 8); return o[1]; }
```

```click
verifying "copying_from_a_struct_does_not_write_its_padding.c";
int32 f(struct P* s, struct P* t, uint8* o) { requires (s as (uint8*)) == o; owns *s; owns *t; }
```

```expect
fail: read of uninitialized storage
```
