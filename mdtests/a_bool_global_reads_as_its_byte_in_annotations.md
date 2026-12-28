# A `bool` global reads as its byte tested against zero in annotations

A `bool` global named in a contract or proof step reads its one-byte cell
and tests the byte against zero, the same read the C body makes when it
reads the global. `bool` has no C pointer type, so the read goes through the
byte address of the global's storage. Every form that reads the cell works
this way: a bare name, a cast, `old`, `exact`, and a precondition. Before
this fix, each of these lowered to a type mismatch, and the fact
`(exact(flag) as int32) == 0 or ...` that verification proves for
`read_flag` could not be lowered again after it was raised.

```c filename=bool_globals.c
#include <stdbool.h>

bool flag;

int read_flag(void) { return flag; }

bool read_flag_bool(void) { return flag; }

int read_set_flag(void) { return flag; }
```

```click
verifying "bool_globals.c";

int32 read_flag() {
    views flag;
    ensures result == 0 or result == 1;
    ensures (flag as int32) <= 1;
} by {
    have flag implies true;
    step_until(function.exit);
}

Bool read_flag_bool() {
    views flag;
    ensures result == old(flag);
    ensures result == exact(flag);
}

int32 read_set_flag() {
    views flag;
    requires flag;
    ensures result == old(flag as int32);
}
```

```expect
pass
```
