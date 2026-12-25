# A byte index keeps to a field of a twelve-byte struct

Twelve is not a power of two, so the bounds on `i` must rule out wrapping.

```c filename=a.c
struct w3 { char c; int x; int y; };
int f(const struct w3 *s, int i) {
    int r;
    r = ((const unsigned char *)(const void *)s)[12*i + 4];
    return r;
}
```

```click
verifying "a.c";
int32 f(const struct w3* s, int32 i) {
    views s[0..4];
    requires 0 <= i;
    requires i < 4;
    ensures result == result;
}
```

```expect
pass
```
