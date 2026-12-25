# A loop's call advances a local pointer through its address

Each pass hands `&p` to `advance`, whose postcondition compares the pointer
stored at `*pp` before and after the call. At the loop head `p` holds a fresh
value, and the read through `&p` names that same value, so the call's
postcondition carries the invariant `p == c + i` to the next pass.

```c filename=loop_call_advances_pointer.c
#include <stdlib.h>
#include <stdint.h>

void advance(uint8_t **pp) {
    *pp = *pp + 1;
}

int walk(size_t n) {
    uint8_t *c = malloc(n + 1);
    if (c == 0) {
        return 0;
    }
    uint8_t *p = c;
    size_t i = 0;
    while (i < n) {
        advance(&p);
        i = i + 1;
    }
    free(c);
    return 1;
}
```

```click
verifying "loop_call_advances_pointer.c";

import click::integer;

void advance(uint8_t **pp) {
    owns pp[0..1];
    owns uninitialized(pp[0][0..1]);
    ensures pp[0] == old(pp[0]) + 1u64;
}

int32 walk(size_t n) {
    requires n < 1000u64;
    ensures result == 0 or result == 1;
} by {
    step();
    step();
    branch {
        true => {
            step_until(function.exit);
            close();
        }
        false => {}
    }
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        owns c[0u64..n + 1u64];
        invariant i <= n;
        invariant same_allocation(p, c);
        invariant p == c + i;
        maintain by {
            have load<uint8*>(&p) == p by { close(); }
            step();
            have p == at(loop(0).head, p) + 1u64 by { close(); }
            have i + 1u64 <= n by { close(); }
            have p == c + (i + 1u64) by { close(); }
            have same_allocation(p, c) by { close(); }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
