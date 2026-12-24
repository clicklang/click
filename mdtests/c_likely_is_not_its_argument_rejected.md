# `likely(5)` is not 5

`likely(x)` applies `!!`, so a compiled `f(5)` returns 1. The macro used to
stand for its argument, and this false claim verified.

```c filename=likely.c
#define likely(x) __builtin_expect(!!(x), 1)
int f(int x) { return likely(x); }
```

```click
verifying "likely.c";
int32 f(int32 x) { requires x == 5; ensures result == 5; }
```

```expect
fail: unclosed goal
```
