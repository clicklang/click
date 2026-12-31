# An empty range shows no byte position

`p[n..n]` holds no byte, so it can be held for any `n` and says nothing of `b + n * 4`.

```c filename=an_empty_range_shows_no_byte_position.c
int f(int *p, unsigned long n) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *q = b + n * 4;
    return q == q;
}
```

```click
verifying "an_empty_range_shows_no_byte_position.c";

int32 f(int32* p, uint64 n) {
    owns p[n..n];
    requires n <= 1000;
    ensures result == 1;
}
```

```expect
fail: pointer arithmetic left
```
