# `likely(x)` and `unlikely(x)` are 1 or 0

Both macros apply `!!` to their argument, so `likely(5)` and `unlikely(2)`
are 1. A pointer argument works too, and a condition is taken as before.

```c filename=likely.c
#define likely(x) __builtin_expect(!!(x), 1)
#define unlikely(x) __builtin_expect(!!(x), 0)

int f(int x) {
    int *p = &x;
    int seen = 0;
    if (likely(x)) seen = seen + 10;
    if (unlikely(p)) seen = seen + 20;
    return seen + likely(x) + unlikely(x - 3) + unlikely(x - 5);
}
```

```click
verifying "likely.c";
int32 f(int32 x) { requires x == 5; ensures result == 32; }
```

```expect
pass
```
