# An enum payload may shadow an array parameter without inheriting its state

```c filename=out.c
void run(char *buf) { buf[0] = 2; }
```
```click
verifying "out.c";

spec enum Box { Ptr(uint8*), }
function first(q: uint8*, arg: Box) -> uint8 {
    match arg { Box::Ptr(q) => q[0], }
}
void run(char buf[]) {
    owns buf[0..1];
    requires buf[0] == 1u8;
    ensures 1 == 2;
} by {
    have first(old(buf as (const uint8 *)), Box::Ptr(buf as (const uint8 *))) == 1u8 by { close(); }
    step_until(function.exit);
    have first(old(buf as (const uint8 *)), Box::Ptr(buf as (const uint8 *))) == 2u8 by { close(); }
}
```

```expect
fail: reads memory through a pointer not carried by its array parameter
```
