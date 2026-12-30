# a partly unwritten source does not write a lost object

`part` hands back `a[0]` unwritten, and the second half of the source holds no
value.

```c filename=a_partly_unwritten_source_does_not_write_a_lost_object.c
#include <string.h>
void part(int *a);

int f(int *a, const int *b) {
    part(a);
    memcpy(a, b, 8);
    return a[1];
}
```

```click
verifying "a_partly_unwritten_source_does_not_write_a_lost_object.c";

extern void part(int32* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}

int32 f(int32* a, const int32* b) {
    owns a[0..2];
    views b[0..1];
    views uninitialized(b[1..2]);
}
```

```expect
fail: representation copy
```
