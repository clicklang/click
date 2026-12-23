# An `allocates` result is no pointer the caller held

`allocates(result, n)` is `produces allocation(result, n)` of an allocation
the call creates: a block no pointer that existed before the call reaches,
as none reaches `malloc`'s. So the returned pointer differs from any pointer to
live memory, even memory the caller only views. A pointer the contract does not
say is live may have been freed, and its address handed out again.

```c filename=an_allocates_result_is_no_pointer_the_caller_held.c
#include <stdlib.h>

int *fresh_int(void);

int differs(int *held) {
    int *p = fresh_int();
    int different = p != held;
    free(p);
    return different;
}
```

```click
verifying "an_allocates_result_is_no_pointer_the_caller_held.c";

extern int32* fresh_int() {
    allocates(result, 4);
    produces *result;
    ensures result != 0;
}

int32 differs(int32* held) {
    views held[0..1];
    ensures result == 1;
}
```

```expect
pass
```
