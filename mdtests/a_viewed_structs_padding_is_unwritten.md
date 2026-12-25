# A viewed struct's padding is unwritten

`views *s` promises the fields `c` and `x`. No caller need have written the
three bytes between them, so `first` may not read one, even to return a value
its contract leaves open. `caller` meets the contract without writing any.

```c filename=padding.c
struct record { char c; int x; };

int first(const struct record *s) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    return p[1];
}

int caller(void) {
    struct record r;
    r.c = 1;
    r.x = 2;
    return first(&r);
}
```

```click
verifying "padding.c";
int32 first(const struct record* s) {
    views *s;
    ensures result == result;
}
int32 caller() {
    ensures result == result;
}
```

```expect
fail: read of uninitialized storage
```
