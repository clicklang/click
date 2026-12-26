# `memset` writes borrowed bytes a call lost

`memset` promises each byte written, and the proof names the bytes the function
owes its caller.

```c filename=t.c
#include <string.h>
void take(unsigned char *a);
void rewrite(unsigned char *a) {
    a[0] = 1;
    a[1] = 1;
    take(a);
    memset(a, 0, 2);
}
```

```click
verifying "t.c";
extern void take(uint8* a) {
    consumes a[0..2];
    produces uninitialized(a[0..2]);
}
void rewrite(uint8* a) {
    owns uninitialized(a[0..4]);
} by {
    step_until(function.exit);
    instantiate((0u64..2u64).all(|k| { defined(a[k]) and a[k] == (0 as uint8) }), 0u64);
    instantiate((0u64..2u64).all(|k| { defined(a[k]) and a[k] == (0 as uint8) }), 1u64);
    close();
}
```

```expect
pass
```
