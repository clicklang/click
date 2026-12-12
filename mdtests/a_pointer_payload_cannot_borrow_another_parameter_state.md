# An unrelated array parameter cannot supply a payload read's state

The pure function's `q` has a memory state, but its body reads through `p`,
which was unpacked from an algebraic value. Reusing `q` at the entry state
must not let a store prove an impossible postcondition.

```c filename=out.c
void run(char *buf) { buf[0] = 2; }
```
```click
verifying "out.c";

spec enum Box { Ptr(uint8*), }
function first(arg: Box, q: uint8*) -> uint8 {
    match arg { Box::Ptr(p) => p[0], }
}
void run(char buf[]) {
    owns buf[0..1];
    requires buf[0] == 1u8;
    ensures 1 == 2;
} by {
    have first(Box::Ptr(buf as (const uint8 *)), old(buf as (const uint8 *))) == 1u8 by { close(); }
    step_until(function.exit);
    have first(Box::Ptr(buf as (const uint8 *)), old(buf as (const uint8 *))) == 2u8 by { close(); }
}
```

```expect
fail: reads memory through a pointer not carried by its array parameter
```
