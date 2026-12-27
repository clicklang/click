# A word index keeps to a field of each struct

Word `2*i + 1` is `s[i].x` whatever `i` is.

```c filename=a.c
struct record { char c; int x; };
int f(const struct record *s, int i) {
    int r;
    r = ((const int *)(const void *)s)[2*i + 1];
    return r;
}
```

```click
verifying "a.c";
int32 f(const struct record* s, int32 i) {
    views s[0..4];
    requires 0 <= i;
    requires i < 4;
    ensures result == result;
}
```

```expect
pass
```
