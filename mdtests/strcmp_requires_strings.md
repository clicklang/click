# strcmp requires terminated strings

```c filename=compare.c
#include <string.h>
int probe(const char *p) { return strcmp(p, "x"); }
```

```click
verifying "compare.c";
int32 probe(const char* p) {
    ensures result == result;
}
```

```expect
fail: cstr_at
```
