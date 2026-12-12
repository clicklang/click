# Unknown system headers remain unsupported

```c filename=main.c
#include <ctype.h>

int32 run() {
    return 0;
}
```

```click
verifying "main.c";

int32 run() {
    ensures result == 0;
}
```

```expect
fail: system header `<ctype.h>` is not supported for x86_64-unknown-linux-gnu (userspace)
```
