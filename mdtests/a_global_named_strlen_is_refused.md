# A global named `strlen` is refused

The linker has one symbol per name. A call of the library's `strlen` in another
file binds to this object, and the program jumps into its bytes and crashes.

```c filename=length.c
#include <string.h>

size_t length(const char *s) {
    size_t n = strlen(s);
    return n;
}
```

```c filename=a_global_named_strlen_is_refused.c
int strlen;

int one(void) {
    return 1;
}
```

```click
target "x86_64-unknown-linux-gnu";
verifying "length.c";
verifying "a_global_named_strlen_is_refused.c";

uint64 length(const char* s) {
    let len: uint64;
    views click::c::string::cstr_at(s, len);
    ensures result == len;
}

int32 one() {
    ensures result == 1;
}
```

```expect
fail: global `strlen` with external linkage is not supported
```
