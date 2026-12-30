# `strncasecmp` of equal text is zero

The first `n` bytes of the two strings agree, so no locale compares them
unequal. Each string is readable for `n` bytes, or through its terminator.

```c filename=fold.c
#include <strings.h>
int same(const char *a, const char *b) { return strncasecmp(a, b, 4); }
```

```click
import click::bytes;
import click::c::strings;

verifying "fold.c";

int32 same(const char *a, const char *b) {
    requires a != 0 and b != 0;
    views strings::bounded_at(a, 4u64, 4u64);
    views strings::bounded_at(b, 4u64, 4u64);
    requires bytes::same_content(a, 4u64, b, 4u64);
    ensures result == 0;
}
```

```expect
pass
```
