# An integer one-past address may be another object's start

C11 6.5.9p6 lets one past the end of `a` coincide with the start of `b`. The
pointer comparison is refused
(`a_one_past_the_end_pointer_is_not_compared_with_another_object.md`); the
comparison of the two addresses as integers is refused too, since its answer depends
on object placement. Previously the distinct blocks decided it `0`.

```c filename=an_integer_one_past_address_may_be_another_objects_start.c
#include <stdint.h>
int32 f(void) { int32 a[2]; int32 b[2]; return (uintptr_t)(a + 2) == (uintptr_t)b; }
```

```click
verifying "an_integer_one_past_address_may_be_another_objects_start.c";

int32 f() {
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
