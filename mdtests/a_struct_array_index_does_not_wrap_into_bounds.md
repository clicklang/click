# A struct array index does not wrap into bounds

`k * 8` is `0` in 64 bits, but element `2^61` is not in the array. The byte
distance `(int64)k * 8` must not overflow, before any bound is asked.

```c filename=a.c
struct pair { int a; int b; };
int f(unsigned long k) {
    struct pair s;
    s.a = 7;
    s.b = 7;
    struct pair a[2];
    int b = 1;
    *(a + k) = s;
    return b;
}
```

```click
verifying "a.c";
int32 f(uint64 k) { requires k == 2305843009213693952; ensures result == 1; }
```

```expect
fail: produced undefined behavior: signed overflow
```
