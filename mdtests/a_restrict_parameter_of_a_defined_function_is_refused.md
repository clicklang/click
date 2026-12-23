# A `restrict` parameter of a defined function is refused

GCC at `-O2` assumes that the store through `b` leaves `*a` alone and returns 1.

```c filename=promise.c
int last(int *restrict a, int *restrict b) { *a = 1; *b = 2; return *a; }
```

```click
verifying "promise.c";

int32 last(int32* a, int32* b) { requires a == b; owns *a; ensures result == 2; }
```

```expect
fail: `restrict` is supported only in a prototype
```
