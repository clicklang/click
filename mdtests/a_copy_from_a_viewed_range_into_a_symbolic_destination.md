# A copy from a viewed range into a symbolic destination

The caller's view says every byte of `s` is written, although `b` may not be and
neither the size nor the offset is a constant.

```c filename=copy.c
#include <string.h>
void f(char *b, const char *s, int pos, int size, int n) { memcpy(b + pos, s, size); }
```

```click
verifying "copy.c";

void f(char *b, const char *s, int32 pos, int32 size, int32 n) {
    requires b != 0 and s != 0;
    requires 0 <= pos and pos < n;
    requires 0 < size;
    requires to_integer(size as uint64) <= to_integer((n as uint64) - (pos as uint64));
    owns uninitialized(b[0..n]);
    views s[0..size];
}
```

```expect
pass
```
