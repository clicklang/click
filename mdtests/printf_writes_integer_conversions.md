# `printf` writes integer conversions

`%d`, `%5u` and `%ld` each read the next variable argument.

```c filename=printf_writes_integer_conversions.c
#include <stdio.h>

int report(int count, unsigned int size, long total)
{
    return printf("%d items, %5u bytes, %ld total\n", count, size, total);
}
```

```click
verifying "printf_writes_integer_conversions.c";
import click::c::stdio::{stream};

int32 report(int32 count, uint32 size, int64 total) {
    owns out: stream(stdout);
}
```

```expect
pass
```
