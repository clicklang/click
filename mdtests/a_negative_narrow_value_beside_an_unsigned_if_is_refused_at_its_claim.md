# A negative narrow value beside an unsigned `if` is refused at its claim

On the path where `f` is `-1`, `plain` returns `4294967295` and the
postcondition names `1`. The proof search compares `f` with the `uint32`
conditional and then rewrites `f` to `-1`. That goal is stated as
`4294967295 == (if ..)`, the word `-1` denotes at the conditional's type.

```c filename=t.c
#include <stdint.h>
uint32_t plain(int8_t f, uint32_t v) {
    if (f != -1) { return v; }
    return 4294967295u;
}
```

```click
verifying "t.c";

uint32 plain(int8 f, uint32 v) {
    ensures result == (if f != -1 { v } else { 1 });
}
```

```expect
fail: unclosed goal
```
