# A store through an owned alias updates the local

`same` returns its argument and the ownership of `x`, so `a[0] = 7` writes `x`.

```c filename=alias.c
extern int32* same(int32* p);
int32 f(void) {
    int32 x = 1;
    int32* a = same(&x);
    a[0] = 7;
    return x;
}
```

```click
verifying "alias.c";

extern int32* same(int32* p) {
    consumes p[0..1];
    produces result[0..1];
    ensures result == p;
    ensures result[0] == old(p[0]);
}

int32 f() {
    ensures result == 7;
}
```

```expect
pass
```
