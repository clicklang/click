# A loop's call writing a local pointer forgets the pointer's entry value

The read through `&p` at the loop head names the head's own value of `p`. It
does not name the value stored before the loop, which `advance` replaces on
every pass.

```c filename=loop_call_forgets_pointer.c
void advance(uint8 **pp) {
    *pp = *pp + 1;
}
void walk(uint8 *c, uint64 n) {
    uint8 *p;
    uint64 i;
    p = c;
    i = 0;
    while (i < n) {
        advance(&p);
        i = i + 1;
    }
}
```

```click
verifying "loop_call_forgets_pointer.c";

import click::integer;

void advance(uint8 **pp) {
    owns pp[0..1];
    owns pp[0][0..1];
    ensures pp[0] == old(pp[0]) + 1u64;
}

void walk(uint8 *c, uint64 n) {
    requires c != 0;
    requires n < 1000u64;
    owns c[0u64..n + 1u64];
    ensures true;
} by {
    step_until(loop(0).entry);
    have load<uint8*>(&p) == c by { close(); }
    loop {
        decreases to_integer(n) - to_integer(i);
        owns c[0u64..n + 1u64];
        invariant i <= n;
        maintain by {
            have load<uint8*>(&p) == c by { close(); }
        }
    }
}
```

```expect
fail: could not establish `load<uint8*>(&p) == c`
```
