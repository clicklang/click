# printf refuses a `long long` for `%ld`

```c filename=printf_long_requires_long.c
#include <stdio.h>
int report(long long value) {
    return printf("%ld", value);
}
```

```click
verifying "printf_long_requires_long.c";
import click::c::stdio::{stream};

int32 report(long long value) {
    owns out: stream(stdout);
}
```

```expect
fail:unproved obligation: `click::c::stdio::format_accepts(
```
