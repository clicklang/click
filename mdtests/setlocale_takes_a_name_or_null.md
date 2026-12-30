# `setlocale` takes a name or null

A null name asks which locale is in use, and lends no string.

```c filename=t.c
#include <locale.h>
int query(void) { return setlocale(LC_NUMERIC, NULL) != 0; }
int choose(const char *name) { return setlocale(LC_NUMERIC, name) != 0; }
int plain(void) { return setlocale(LC_NUMERIC, "C") != 0; }
```

```click
import click::c::string;

verifying "t.c";

int32 query() {
    ensures result == 0 or result == 1;
}

int32 choose(const char *name) {
    let n: uint64;
    requires name != 0;
    views string::cstr_at(name, n);
    ensures result == 0 or result == 1;
}

int32 plain() {
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
