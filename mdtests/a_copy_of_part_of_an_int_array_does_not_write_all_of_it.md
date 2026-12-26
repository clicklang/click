# A copy of part of an int array does not write all of it

Six of the eight bytes are copied.

```c filename=a_copy_of_part_of_an_int_array_does_not_write_all_of_it.c
#include <string.h>
void f(int *o, int *s) { memcpy(o, s, 6); }
```

```click
verifying "a_copy_of_part_of_an_int_array_does_not_write_all_of_it.c";
resource bi(o: int32*) { owns o[0..2]; }
void f(int32* o, int32* s) { consumes uninitialized(o[0..2]); views s[0..2]; produces bi(o); ensures 0 == 0; } by { step_until(function.exit); fold(bi(o)); close(); }
```

```expect
fail: a body that may hold unwritten bytes holds them as `uninitialized(...)`
```
