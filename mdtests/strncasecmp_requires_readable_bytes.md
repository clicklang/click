# `strncasecmp` requires readable bytes

`b` is readable for two bytes and nothing says that one of them ends it.

```c filename=fold.c
#include <strings.h>
int same(const char *a, const char *b) { return strncasecmp(a, b, 4); }
```

```click
import click::c::strings;

verifying "fold.c";

int32 same(const char *a, const char *b) {
    requires a != 0 and b != 0;
    views strings::bounded_at(a, 4u64, 4u64);
    views b[0u64..2u64];
}
```

```expect
fail: call to `strncasecmp` needs a held `bounded_at` instance to give `b` its value
```
