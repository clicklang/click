# A loop lends the one element memset wrote

`memset` writes `a[1]`, and each pass lends it to a call that only reads. The
element comes back written, though its neighbours never were.

```c filename=a_loop_lends_the_one_element_memset_wrote.c
#include <string.h>
void keep(const unsigned char *p);
int f(int n) {
    unsigned char a[3];
    memset(&a[1], 1, 1);
    int i = 0;
    while (i < n) { keep(&a[1]); i = i + 1; }
    return 0;
}
```

```click
verifying "a_loop_lends_the_one_element_memset_wrote.c";
extern void keep(const uint8* p) { views *p; }
int32 f(int32 n) { ensures result == 0; } by {
    step_until(loop(0).entry);
    loop { decreases to_integer(n) - to_integer(i); invariant 0 <= i; }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
