# A viewed struct, and an array of them, is passed on whole

The callee's clause claims the same fields and no more.

```c filename=padding.c
struct record { char c; int x; };

int one(const struct record *s) {
    return s->x;
}

int many(const struct record *s, int n) {
    return s[0].x;
}

int f(const struct record *s) {
    return one(s);
}

int g(const struct record *s, int n) {
    return many(s, n);
}
```

```click
verifying "padding.c";
int32 one(const struct record* s) {
    views *s;
    ensures result == s->x;
}
int32 many(const struct record* s, int32 n) {
    requires 0 < n;
    requires n < 100;
    views s[0..n];
    ensures result == s[0].x;
}
int32 f(const struct record* s) {
    views *s;
    ensures result == s->x;
}
int32 g(const struct record* s, int32 n) {
    requires 0 < n;
    requires n < 100;
    views s[0..n];
    ensures result == s[0].x;
}
```

```expect
pass
```
