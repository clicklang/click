# A viewed struct is not passed on as initialized bytes

`sum` may read all eight bytes, and nothing wrote the padding.

```c filename=padding.c
struct record { char c; int x; };

int sum(const unsigned char *p) {
    return p[0] + p[1];
}

int f(const struct record *s) {
    return sum((const unsigned char *)(const void *)s);
}
```

```click
verifying "padding.c";
int32 sum(const uint8* p) {
    views p[0..8];
    ensures result == result;
}
int32 f(const struct record* s) {
    views *s;
    ensures result == result;
}
```

```expect
fail: holds its range as initialized, but the caller has not initialized every byte of it
```
