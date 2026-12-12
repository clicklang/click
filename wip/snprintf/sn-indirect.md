# A pointer in an algebraic value cannot supply memory to a pure function

The address stays equal across the store. Treating the two reads as the same
function application would identify 1 with 2.

```c filename=out.c
void run(char *buf) { buf[0] = 2; }
```
```click
verifying "out.c";

spec enum Box { Ptr(uint8*), }
function read_byte(p: uint8*) -> uint8 { p[0] }
function first(arg: Box) -> uint8 {
    match arg { Box::Ptr(p) => read_byte(p), }
}
void run(char buf[]) {
    owns buf[0..1];
    requires buf[0] == 1u8;
    ensures 1 == 2;
} by {
    have first(Box::Ptr(buf as (const uint8 *))) == 1u8 by { close(); }
    step_until(function.exit);
    have first(Box::Ptr(buf as (const uint8 *))) == 2u8 by { close(); }
}
```

```expect
fail: reads memory without a pointer or array parameter
```
