# A claimed position that may wrap bounds no other

A `uint64` index past `INT64_MAX` moves the pointer back, so `defined(p + n)`
can be the position just below `p`. It then says nothing of `p + i`.

```c filename=wrapped_position.c
int f(int *y, unsigned long n, unsigned long i) { return 0; }
```

```click
verifying "wrapped_position.c";

int32 f(int32* y, uint64 n, uint64 i) {
    requires defined((y as (uint8*)) + n);
    requires i <= n;
    ensures defined((y as (uint8*)) + i);
}
```

```expect
fail: goal: block of y contains
```
