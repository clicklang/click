# Bytes copied under an int pointer are not read as an int

The copy writes every byte of `*o`, but bytes give a typed name no value of its type.

```c filename=bytes_copied_under_an_int_pointer_are_not_read_as_an_int.c
#include <string.h>
int f(int *o, unsigned char *s) { memcpy(o, s, 4); return *o; }
```

```click
verifying "bytes_copied_under_an_int_pointer_are_not_read_as_an_int.c";
int32 f(int32* o, uint8* s) { owns uninitialized(o[0..1]); views s[0..4]; ensures result == result; }
```

```expect
fail: read of uninitialized storage
```
