# A loop cannot lend the element beside the one memset wrote

`memset` writes `a[1]`. Nothing writes `a[2]`, which the loop lends to a call
that reads it.

```c filename=a_loop_cannot_lend_the_element_beside_the_one_memset_wrote.c
#include <string.h>
void keep(const unsigned char *p);
int f(int n) {
    unsigned char a[3];
    memset(&a[1], 1, 1);
    int i = 0;
    while (i < n) { keep(&a[2]); i = i + 1; }
    return 0;
}
```

```click
verifying "a_loop_cannot_lend_the_element_beside_the_one_memset_wrote.c";
extern void keep(const uint8* p) { views *p; }
int32 f(int32 n) { ensures result == 0; } by {
    step_until(loop(0).entry);
    loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i; }
    step_until(function.exit);
    close();
}
```

```expect
fail: the caller has not initialized every byte of it
```
