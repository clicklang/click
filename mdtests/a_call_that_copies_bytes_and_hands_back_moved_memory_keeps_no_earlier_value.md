# A call that copies bytes and hands back moved memory keeps no earlier value

`give` copies `s` into `d` and hands back a box around `y`. The equality of the two
representations says nothing of `y`, so its value 2 from before the call is gone.

```c filename=a_call_that_copies_bytes_and_hands_back_moved_memory_keeps_no_earlier_value.c
#include <stddef.h>
void hide(int *y);
void give(unsigned char *d, const unsigned char *s, size_t n, int *y);
int f(void) {
    int y = 2;
    int s = 5;
    int d;
    hide(&y);
    give((unsigned char *)(void *)&d, (const unsigned char *)(void *)&s, sizeof(s), &y);
    return y;
}
```

```click
resource box(a: int32) {
    field q: int32*;
    owns *q;
}

verifying "a_call_that_copies_bytes_and_hands_back_moved_memory_keeps_no_earlier_value.c";

extern void hide(int32* y) { consumes *y; ensures *y == old(*y); }
extern void give(uint8* d, const uint8* s, uint64 n, int32* y) {
    requires n == 4u64;
    views s[0..n];
    owns uninitialized(d[0..n]);
    produces r: box(0);
    ensures r.q == y;
    ensures representation(d[0..n]) == old(representation(s[0..n]));
}

int32 f() {
    ensures result == 2;
} by {
    step_until(call(give, 0).entry);
    let { r: held } = step(give);
    let { q: l } = unfold(held);
    have l == &y by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: result == 2
```
