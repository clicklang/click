# A conditional cannot test a standard macro Click's header leaves out

The real `<stdint.h>` defines `INT32_MAX`, so a compiled `f` returns 1.
Click's version of the header does not define it. The conditional used to
take the `#else` branch, and this false claim verified.

```c filename=limit.c
#include <stdint.h>
int f(void) {
#ifdef INT32_MAX
    return 1;
#else
    return 2;
#endif
}
```

```click
verifying "limit.c";
int32 f() { ensures result == 2; }
```

```expect
fail: cannot test the standard macro `INT32_MAX`: the standard `<stdint.h>` defines it
```
