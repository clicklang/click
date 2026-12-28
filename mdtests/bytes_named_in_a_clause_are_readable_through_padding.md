# A clause that names a struct's bytes makes its padding readable

`views (s as (uint8*))[0..8]` asks the caller for all eight bytes written,
so `f` may read any of them.

```c filename=padding.c
struct record { char c; int x; };

int f(const struct record *s) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    return p[1];
}
```

```click
verifying "padding.c";
int32 f(const struct record* s) {
    views (s as (uint8*))[0..8];
    ensures result == (s as (uint8*))[1];
}
```

```expect
pass
```
