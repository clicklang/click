# A byte `memset` keeps the elements written past it

`p[4..6]` was written as `short`, and the `memset` writes `p[0..3]` as bytes. The call then takes
only `p[0..2]`.

```c filename=a_byte_memset_keeps_the_elements_written_past_it.c
#include <string.h>
void fill(short *q);
void use(short *q);
int f(short *p) {
    fill(p + 4);
    memset(p, 0, 6);
    use(p);
    return p[5];
}
```

```click
resource pair(q: int16*) { owns uninitialized(q[0..2]); }

verifying "a_byte_memset_keeps_the_elements_written_past_it.c";
extern void fill(int16* q) { consumes uninitialized(q[0..2]); produces q[0..2]; }
extern void use(int16* q) { owns pair(q); }
int32 f(int16* p) {
    consumes uninitialized(p[0..6]);
} by {
    step();
    step();
    fold(pair(p));
    step();
    unfold(pair(p));
    step_until(function.exit);
}
```

```expect
pass
```
