# A loop that lends a resource can change the pointer it hides

Each `rep` may put another block in `b->d`, so the address saved before the loop
need not be the one there after it.

```c filename=t.c
#include <stdint.h>
struct buf { int *d; int n; };
void rep(struct buf *b);
int f(struct buf *b, int n) {
    uintptr_t d = (uintptr_t)b->d;
    while (n > 0) {
        rep(b);
        n = n - 1;
    }
    return d == (uintptr_t)b->d;
}
```

```click
verifying "t.c";

resource B(b: struct buf*) {
    owns *b;
    let q: int32* where b->d == q;
    owns q[0..1];
}

extern void rep(struct buf* b) { owns B(b); ensures 0 == 0; }

int32 f(struct buf* b, int32 n) {
    requires aligned(b, 8);
    requires n >= 0;
    owns B(b);
    ensures result == 1;
} by {
    with (B(b)) { step(); step(); }
    loop { owns B(b); decreases n; }
    unfold(B(b));
    step();
    fold(B(b));
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
