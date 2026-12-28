# Unfolding a resource does not make its struct's padding readable

`caller` folds the resource over a struct whose padding it never wrote.

```c filename=padding.c
struct record { char c; int x; };

int first(struct record *s) {
    const unsigned char *p = (const unsigned char *)(const void *)s;
    return p[1];
}

int caller(void) {
    struct record a;
    a.c = 1;
    a.x = 2;
    return first(&a);
}
```

```click
verifying "padding.c";
resource whole(p: struct record*) {
    owns *p;
}
int32 first(struct record* s) {
    owns whole(s);
    ensures result == result;
} by {
    unfold(whole(s));
    step_until(function.exit);
    fold(whole(s));
    close();
}
int32 caller() {
    ensures result == result;
} by {
    step();
    step();
    step();
    fold(whole(&a));
    step();
    unfold(whole(&a));
    step();
}
```

```expect
fail: read of uninitialized storage
```
