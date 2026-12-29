# A field read at any index is clear of padding

`s[i].x` and `t->v[i]` keep to fields wherever `i` lands, so neither owes
anything about the padding after `c`.

```c filename=padding.c
struct record { char c; int x; };
struct table { char c; int v[4]; };

int element(const struct record *s, int n, int i) {
    return s[i].x;
}

int slot(const struct table *t, int i) {
    return t->v[i];
}
```

```click
verifying "padding.c";
int32 element(const struct record* s, int32 n, int32 i) {
    requires 0 <= i;
    requires i < n;
    requires n < 100;
    views s[0..n];
    ensures result == s[i].x;
}
int32 slot(const struct table* t, int32 i) {
    requires 0 <= i;
    requires i < 4;
    views *t;
    ensures result == t->v[i];
}
```

```expect
pass
```
