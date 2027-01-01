# A new owner cannot assume its own model bounds

Opening an existing packet can use its bounds when calculating the number
of remaining units. Folding one must first show that the calculation is
defined. Here `n` could be the least signed integer.

```c filename=packet.c
void pack(void *p, int n) {}
```

```click
verifying "packet.c";
abstract resource unit(p: void*);
resource packet(p: void*) {
    field used: int32;
    fact 0 <= used;
    fact used <= 1;
    owns (1 - used) of unit(p);
}
void pack(void* p, int32 n) {
    produces s: packet(p);
} by {
    let s = fold(packet(p), { used: n });
    step_until(function.exit);
    close();
}
```

```expect
fail: declared resource quantity may have undefined behavior
```
