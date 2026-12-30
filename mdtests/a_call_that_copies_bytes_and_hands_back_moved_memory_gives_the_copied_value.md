# A call that copies bytes and hands back moved memory gives the copied value

`give` copies `s` into `d` and hands back a box around `y`. Forgetting what the box
holds leaves `d` with the value the equal representations give it.

```c filename=a_call_that_copies_bytes_and_hands_back_moved_memory_gives_the_copied_value.c
#include <stddef.h>
void hide(int *y);
void give(unsigned char *d, const unsigned char *s, size_t n, int *y);
int f(void) {
    int y = 2;
    int s = 5;
    int d;
    hide(&y);
    give((unsigned char *)(void *)&d, (const unsigned char *)(void *)&s, sizeof(s), &y);
    return d;
}
```

```click
import click::bytes;
resource box(a: int32) {
    field q: int32*;
    owns *q;
}

verifying "a_call_that_copies_bytes_and_hands_back_moved_memory_gives_the_copied_value.c";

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
    ensures result == 5;
} by {
    step_until(call(give, 0).entry);
    apply(bytes::decode_signed(&s));
    have defined((&s)[0]) by { close(); }
    let { r: held } = step(give);
    apply(bytes::decode_signed(&d));
    have defined((&d)[0]) by { close(); }
    let { q: l } = unfold(held);
    have l == &y by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
