# printf refuses a `long` for `%lld`

```c filename=printf_long_long_requires_long_long.c
#include <stdio.h>
int report(long value) {
    return printf("%lld", value);
}
```

```click
verifying "printf_long_long_requires_long_long.c";
import click::c::stdio::{stream};

int32 report(long value) {
    owns out: stream(stdout);
}
```

```expect
fail:unproved obligation: `click::c::stdio::format_accepts(
```
