# A requirement names no point of the body

A requirement holds at entry, before the body runs, so it cannot read a
call's result or a state the body reaches. This used to stop with
"internal error: elaboration could not type this C value"; it is now a
type error.

```c filename=g.c
unsigned f(unsigned x) { return x; }
unsigned g(unsigned x) {
    unsigned y = f(x);
    return y;
}
```

```click
verifying "g.c";
uint32 f(uint32 x) { ensures result == x; }
uint32 g(uint32 x) {
    requires statement(0).call(f, 0).result == x;
    ensures result == x;
}
```

```expect
fail: `at(...)` and call results or parameters name points of `g`'s body, which a requirement precedes
```
