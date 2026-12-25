# A loop's call advances a local pointer through its address

Each pass hands `&p` to `advance`, whose postcondition compares the pointer
stored at `*pp` before and after the call. At the loop head `p` holds a fresh
value, and the read through `&p` names that same value, so the call's
postcondition carries the invariant `p == c + i` to the next pass.

```c filename=loop_call_advances_pointer.c
void advance(uint8 **pp) {
    *pp = *pp + 1;
}
uint8 *walk(uint8 *c, uint64 n) {
    uint8 *p;
    uint64 i;
    p = c;
    i = 0;
    while (i < n) {
        advance(&p);
        i = i + 1;
    }
    return p;
}
```

```click
verifying "loop_call_advances_pointer.c";

import click::integer;

void advance(uint8 **pp) {
    owns pp[0..1];
    owns pp[0][0..1];
    ensures pp[0] == old(pp[0]) + 1u64;
}

uint8 *walk(uint8 *c, uint64 n) {
    requires c != 0;
    requires n < 1000u64;
    owns c[0u64..n + 1u64];
    ensures result == c + n;
} by {
    step_until(loop(0).entry);
    loop {
        decreases to_integer(n) - to_integer(i);
        owns c[0u64..n + 1u64];
        invariant i <= n;
        invariant same_allocation(p, c);
        invariant p == c + i;
        maintain by {
            have load<uint8*>(&p) == p by { close(); }
        }
    }
}
```

```expect
pass
```
