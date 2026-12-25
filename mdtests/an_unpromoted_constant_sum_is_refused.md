# An unpromoted constant sum is refused

The sum of these `unsigned char` constants is the `int` 300, not 44, its
value modulo 256.

```c filename=constants.c
static const int total = (unsigned char)200 + (unsigned char)100;
int sum(void) { return total; }
```

```click
verifying "constants.c";
int32 sum() { ensures result == 44; }
```

```expect
fail: left side evaluated to 300, right side evaluated to 44
```
