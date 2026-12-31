# `memcpy` from a written local leaves the destination readable

The copy carries the initialized bytes of `y` over those of `x`.

```c filename=copy.c
#include <string.h>

int answer(void) {
    int x = 1;
    int y = 5;
    memcpy(&x, &y, sizeof(int));
    return x;
}
```

```click
verifying "copy.c";

int32 answer() {
    ensures result == 5;
} by {
    step_until(call(memcpy, 0).entry);
    step();
    have defined((&x)[0]) by { close(); }
    step();
    close();
}
```

```expect
pass
```
