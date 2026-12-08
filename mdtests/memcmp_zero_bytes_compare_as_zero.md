# A zero count compares equal despite differing stored bytes

```c filename=compare.c
#include <string.h>
int ordered(void) {
    unsigned char left[1] = { 1 };
    unsigned char right[1] = { 2 };
    return memcmp(left, right, 0) == 0;
}
```

```click
import click::bytes;
verifying "compare.c";
int32 ordered() { ensures result == 1; } by {
    step_until(statement(2).call(memcmp, 0).entry);
    let { result: cmp } = step(memcmp);
    have bytes::equal(left, 0u64, right, 0u64, 0u64) by {
        reveal(bytes::equal(left, 0u64, right, 0u64, 0u64));
        have (0u64..0u64).all(|k| { left[0u64 + k] == right[0u64 + k] }) by {
            intro() {
                close();
            }
        }
        close();
    }
    apply(bytes::comparison_zero_when_equal(left, right, 0u64, cmp));
}
```

```expect
pass
```
