# A byte pointer past a held range is refused

`n` may be 1001, and then `b + n * 4` is four bytes past the end of `p[0..1000]`.

```c filename=a_byte_pointer_past_a_held_range_is_refused.c
int f(int *p, unsigned long n) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + n * 4;
    return q == q;
}
```

```click
verifying "a_byte_pointer_past_a_held_range_is_refused.c";

int32 f(int32* p, uint64 n) {
    owns p[0..1000];
    requires n <= 1001;
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left
```
