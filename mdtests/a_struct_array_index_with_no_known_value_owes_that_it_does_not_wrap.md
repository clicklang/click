# A struct array index with no known value owes that it does not wrap

`k` is large enough for `(int64)k * 8` to overflow, but the contract gives it
no single value, so the step cannot decide the overflow. It asks for a proof
that the byte distance does not overflow, with the bounds of the array.

```c filename=a.c
struct pair { int a; int b; };
int f(unsigned long k) {
    struct pair a[2];
    struct pair *p = a + k;
    return 0;
}
```

```click
verifying "a.c";
int32 f(uint64 k) { requires k >= 2305843009213693952; ensures result == 0; }
```

```expect
fail: (to_integer((k as int64)) * 8) <= 9223372036854775807
```
