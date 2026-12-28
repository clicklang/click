# Conditionals on project macros and modeled standard macros are answered

An include guard, a feature macro, `NULL` and `INT_MAX`, which Click's
headers define, and `INT32_MAX` before any header that defines it all have
the value a compiler gives them. `f` returns 31 when compiled.

```c filename=guarded.h
#ifndef GUARDED_H
#define GUARDED_H
#define FEATURE 1
#endif
```

```c filename=answers.c
#include "guarded.h"
#include "guarded.h"
#ifndef INT32_MAX
#define EARLY 1
#endif
#include <stdlib.h>
#include <limits.h>
#include <stdint.h>
int f(void) {
    int seen = 0;
#ifdef FEATURE
    seen = seen + 1;
#endif
#ifdef NULL
    seen = seen + 2;
#endif
#if defined(INT_MAX) && !defined(OTHER)
    seen = seen + 4;
#endif
#ifdef EARLY
    seen = seen + 8;
#endif
#ifndef __cplusplus
    seen = seen + 16;
#endif
    return seen;
}
```

```click
verifying "answers.c";
int32 f() { ensures result == 31; }
```

```expect
pass
```
