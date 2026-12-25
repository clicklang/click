# A machine call over an Integer call is observed

`width(place(b[0]))` is a `uint64` call whose argument is an `Integer` call,
and that call depends on a value read from memory. Comparing the outer call as
an `Integer` observes it. The inner call stays a mathematical argument.

```c filename=observe.c
int f(const unsigned char *b, unsigned long n) {
    return 0;
}
```

```click
verifying "observe.c";

function width(p: Integer) -> uint64 { if p == 3 { 2u64 } else { 1u64 } }
function place(n: uint64) -> Integer { to_integer(n) + 1 }

int32 f(const uint8* b, uint64 n) {
    views b[0..1];
    requires n == width(place(b[0] as uint64));
    ensures result == 0;
} by {
    have to_integer(n) == to_integer(width(place(b[0] as uint64))) by { close(); }
    step();
    close();
}
```

```expect
pass
```
